-- Prove2me | solution 2 for DynApproxIdx.Main.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T22:43:41.27602+00:00
-- url     : https://prove2.me/submissions/3557b7f3-c555-4978-956a-d5c20e8acefe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cc.hex_9c.Thm_DynApproxIdx_Main_fixed_scale_native_edit_and_query_handlers
import Theorems.hex_48.hex_c3.Thm_DynApproxIdx_Main_native_restricted_index_from_operation_invariant
import Theorems.hex_d2.hex_f9.Thm_DynApproxIdx_Main_native_assemble_fixed_scale_coin_invariant
import Theorems.hex_31.hex_37.Thm_DynApproxIdx_Main_native_preserve_fixed_scale_direct_query_invariant
import Theorems.hex_f9.hex_43.Thm_DynApproxIdx_Main_native_initialize_fixed_scale_operation_invariant
import Theorems.hex_ae.hex_f7.Thm_DynApproxIdx_Main_two_phase_rebuilding

open DynApproxIdx.Main DynBrooks MeasureTheory
open DynApproxIdx.Main.FixedScaleDispatch (startPc machine)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Invariant)
open DynApproxIdx.Main.RangeTree.RAM (Block)
set_option maxHeartbeats 1200000

/- This uses the fixed-scale assembly argument of jonas (submission a78b6bff),
   retaining its operation invariant all the way to the restricted index. -/
private theorem compiledLength (code : Block) (pc : ℕ) :
    (code.code pc).length = code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega

private theorem entryRead (l p : ℕ) (u q : ℕ → Program) :
    (machine l p u q)[startPc l p]? = some (.read 0) := by
  unfold machine
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [compiledLength]; exact le_rfl),
      compiledLength, startPc, Nat.sub_self]
  rfl

/-- Compose the handler interface with rebuilding at the very same fixed-scale
exponent e. No conversion to a geometric anchor certificate is needed. -/
private theorem restrictDirectly (c : ℝ) (e : ℕ) (b : ℝ)
    (build : ∃ l p : ℕ, ∀ (d₀ C₀ : ℕ), 0 < C₀ →
      ∃ (u q : ℕ → Program) (K : ℝ) (d : ℕ),
      NativeFixedScaleHandlers.Realizes c e b l p d₀ C₀ u q K d) :
    ∃ (R : Program) (K : ℝ) (d : ℕ), RestrictedIndex c e b R K d := by
  obtain ⟨l,p,choose⟩ := build
  obtain ⟨d₀,C₀,hC,init⟩ := native_initialize_fixed_scale_operation_invariant l p
  obtain ⟨u,q,K,d,hK,hd,hd',hK',runOps⟩ := choose d₀ C₀ hC
  refine ⟨machine l p u q, K, d, native_restricted_index_from_operation_invariant _ _ _ _ _ _
    (native_assemble_fixed_scale_coin_invariant c e b l p u q K d ?_)⟩
  refine ⟨hK, hd', entryRead l p u q, ?_⟩
  intro k hk s σ hseq w hw
  obtain ⟨hS,h4,hlookup,G,J,hG,hstable,hinit,hstep⟩ := runOps k hk s σ hseq w hw
  refine ⟨G, fun η => Invariant (J η) σ k (startPc l p), hG, ?_, ?_⟩
  · intro η
    have hks : k < s := (show k < 2^k from Nat.lt_two_pow_self).trans_le hseq.2.1
    have hwidth : d₀ * Nat.clog 2 (s+3) ≤ w :=
      (Nat.mul_le_mul hd (Nat.clog_mono_right 2 (by omega))).trans hw
    obtain ⟨t,z,ht,htrace,hstate⟩ :=
      init s k w u q σ (J η) η (by omega) hks.le hwidth (hinit η)
    refine ⟨t,z,⟨htrace.completion,htrace.time,?_⟩,hstate,fun _ => ?_⟩
    · intro j hj
      obtain ⟨r,hr,hbound⟩ := htrace.space j hj
      exact ⟨r,hr,hbound.trans hS⟩
    · exact (show (t : ℝ) ≤ (C₀:ℝ)*s by exact_mod_cast ht).trans
        (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg s))
  · intro η i o v hi hv
    have h := hstep η i o v hi hv
    refine ⟨hv.1,hv.2.2.1,h.dispatchRoom,h.edit,h.query,?_⟩
    intro κ pat count heq hdirect z hhandoff
    subst o
    obtain ⟨hz,hcost⟩ :=
      native_preserve_fixed_scale_direct_query_invariant w (J η) σ k (startPc l p)
        _ _ i κ pat count _ _ _ v z (hstable η) hi hdirect hv hhandoff h4 hlookup
    exact ⟨hz, fun _ => hcost.trans_eq (by ring)⟩

/-- The factor 9/4 permits a square even at s = 2, by integrality.
At n = 4, s = 2, the half-budget inequality here is an equality. -/
private theorem halfRisk {n s : ℕ} {a : ℝ} (ha : 0 < a) (hn : 2 ≤ n)
    (hs : 2 ≤ s) (hcomp : 4*n ≤ 9*s) :
    (s : ℝ)^(-(2*a+1)) ≤ (n : ℝ)^(-a) / 2 := by
  have sq : n ≤ s^2 := by
    rcases eq_or_lt_of_le hs with eq | big
    · subst s; norm_num at *; omega
    · have h : 3 ≤ s := big
      nlinarith
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0 : ℝ) < s := by linarith
  calc
    _ = ((s : ℝ)^2)^(-a) / s := by
      rw [← Real.rpow_natCast_mul sp.le 2 (-a), ← Real.rpow_sub_one sp.ne']
      congr 1
      push_cast
      ring
    _ ≤ (n : ℝ)^(-a) / s := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hp (by exact_mod_cast sq) (by linarith)) sp.le
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _) (by norm_num) h2

theorem solution :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
        ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w : ℕ, cw * widthReq k σ ≤ w →
          (∀ j : ℕ, j ≤ σ.length →
            DynBrooks.coinMeasure w {ω | ¬ OpWithin c e C P ω k σ j}
              ≤ ENNReal.ofReal ((nAt k σ j : ℝ) ^ (-a))) ∧
          ∀ ω : ℕ → BitVec w, QueriesCorrect P ω k σ := by
  obtain ⟨c₀, hc₀, e₀, support⟩ := fixed_scale_native_edit_and_query_handlers
  obtain ⟨c,hc,e,H⟩ := two_phase_rebuilding c₀ e₀ hc₀
    (fun b hb => restrictDirectly c₀ e₀ b (support b hb))
  refine ⟨c,hc,e,?_⟩
  intro a ha
  obtain ⟨P,C,cw,spec⟩ := H (2*a+1) (by positivity)
  refine ⟨P,C,cw,?_⟩
  intro k hk σ hvalid w hw
  obtain ⟨correct,phases⟩ := spec k hk σ hvalid w hw
  refine ⟨?_,correct⟩
  intro j hj
  obtain ⟨s,t,A,B,hS,hT,cover,probA,probB⟩ := phases j hj
  have base : 2 ≤ 2^k := (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 2^1 ≤ 2^k)
  have hn : 2 ≤ nAt k σ j := by
    cases j
    · exact base
    · exact base.trans (le_max_right _ _)
  let r := (nAt k σ j : ℝ)^(-a)
  have hr : 0 ≤ r / 2 := by unfold r; positivity
  have hs : coinMeasure w A ≤ ENNReal.ofReal (r/2) :=
    probA.trans (ENNReal.ofReal_le_ofReal (halfRisk ha hn (base.trans hS.1) hS.2.1))
  have ht : coinMeasure w B ≤ ENNReal.ofReal (r/2) :=
    probB.trans (ENNReal.ofReal_le_ofReal (halfRisk ha hn (base.trans hT.1) hT.2.1))
  refine (measure_mono cover).trans ((measure_union_le A B).trans ?_)
  exact (add_le_add hs ht).trans_eq (by rw [← ENNReal.ofReal_add hr hr, add_halves])
