-- Prove2me | solution 1 for PPSLattice.pps_hybrid6_hybrid7_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:44:39.316724+00:00
-- url     : https://prove2.me/submissions/fce3d42b-f058-4c6f-8beb-81ae3d769c7f

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_30.hex_65.Thm_PPSLattice_EventApprox_ofReal_error
import Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point
import Theorems.hex_58.hex_62.Thm_PPSLattice_EventApprox_iidVec_bound
import Theorems.hex_f3.hex_ff.Thm_PPSLattice_tgLaw_uniform_event_gap

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

/-- A middle-hybrid run can request its challenge key at most once. A uniform
pointwise bound on that single law therefore survives all adaptive query steps
with no factor for the number of allowed queries. -/
theorem runMiddleHybrid_key_gap (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw keyLaw' : Finset ℕ → PMF Str) (ε : ℝ≥0∞)
    (hLaw : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
        ((keyLaw S).bind test) true ≤ ((keyLaw' S).bind test) true + ε) :
    ∀ (fuel : ℕ) (state input : Str),
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw fuel state input) true ≤
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw' fuel state input) true + ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    exact le_self_add
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    apply bind_true_le_add_uniform
    intro reply
    cases decPMove reply.2 with
    | guess guess =>
      exact le_self_add
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        apply bind_true_le_add_uniform
        intro ct
        by_cases hit : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hit]
          exact le_self_add
        · simp only [if_neg hit]
          exact ih reply.1 ct
      · simp only [if_neg hQuery]
        exact ih reply.1 []
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid]
        exact hLaw S valid.1 valid.2 _
      · simp only [if_neg valid]
        exact le_self_add

/-- A statistical estimate for the raw simulated output survives the actual
garbling and equivocation calls, key formatting, and adversary's last activation. -/
theorem middleKeyLaw_raw_gap (G : Garb) (F : SEPRF) (equivKey gk maskedChallenge : Str)
    (input garbInput : Finset ℕ → Str) (rawLaw rawLaw' : Finset ℕ → PMF Str)
    (S : Finset ℕ) (ε : ℝ≥0∞)
    (hRaw : ∀ (test : Str → PMF Bool),
      ((rawLaw S).bind test) true ≤ ((rawLaw' S).bind test) true + ε)
    (test : Str → PMF Bool) :
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw S).bind test) true ≤
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw' S).bind test) true + ε := by
  unfold middleKeyLaw
  rw [PMF.bind_bind, PMF.bind_bind]
  exact hRaw _

private theorem bool_test_event {α : Type} (p : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (p.map (fun a => decide (a ∈ S))) true = p.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

/-- The guard-band law of the construction can be replaced in a full vector
at a cost of at most its dimension times the discarded fraction. -/
theorem iid_guarded_tag_event_gap {q B : ℕ} (hq : 4*B+2 < q) (n : ℕ) :
    EventApprox (iidVec (tgLaw q B) n) (iidVec (uniformZq q) n)
      ((n : ℝ≥0∞) * ENNReal.ofReal ((4*(B : ℝ)+2)/q)) := by
  classical
  apply EventApprox.iidVec_bound
  apply EventApprox.ofReal_error (by positivity)
  intro S
  simpa only [bool_test_event] using (tgLaw_uniform_event_gap hq (fun z => decide (z ∈ S)))

private theorem ppsUniformVectorOutput_tag_gap (P : Params) (H : HomEval)
    (payload : Bool) (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) (ε : ℝ≥0∞)
    (p q : PMF (Fin lam → ZMod (P.q lam N))) (h : EventApprox p q ε)
    (test : Str → PMF Bool) :
    ((ppsUniformVectorOutput P H payload lam N istar crs muA p S).bind test) true ≤
    ((ppsUniformVectorOutput P H payload lam N istar crs muA q S).bind test) true + ε := by
  unfold ppsUniformVectorOutput
  dsimp only
  simp only [PMF.bind_bind]
  apply bind_true_le_add_uniform
  intro c
  apply bind_true_le_add_uniform
  intro Pm
  apply bind_true_le_add_uniform
  intro et
  apply bind_true_le_add_uniform
  intro u
  apply bind_true_le_add_uniform
  intro mu
  exact h.bind_point _ _

/-- The adaptive games differ by at most the uniform cost of replacing the
independent tag vector, including arbitrary choices of the recipient set. -/
theorem ppsHybridUniformVector_tag_gap (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (ε : ℝ≥0∞)
    (p q : (N : ℕ) → PMF (Fin lam → ZMod (P.q lam N)))
    (h : ∀ N ≥ 1, EventApprox (p N) (q N) ε) :
    (ppsHybridUniformVector P K sC H F G payload A lam p) true ≤
    (ppsHybridUniformVector P K sC H F G payload A lam q) true + ε := by
  unfold ppsHybridUniformVector ppsMiddleHybrid
  apply bind_true_le_add_uniform
  intro r
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
  · simp only [if_pos hInit]
    have hN := (Finset.mem_Icc.mp hInit.1).1.trans (Finset.mem_Icc.mp hInit.1).2
    apply bind_true_le_add_uniform
    intro nonce
    apply bind_true_le_add_uniform
    intro crs
    apply bind_true_le_add_uniform
    intro gk
    apply bind_true_le_add_uniform
    intro eqKey
    apply bind_true_le_add_uniform
    intro maskedChallenge
    apply runMiddleHybrid_key_gap
    intro S _ _ test
    apply middleKeyLaw_raw_gap
    exact fun test => ppsUniformVectorOutput_tag_gap _ _ _ _ _ _ _ _ S _ _ _ (h _ hN) test
  · simp only [if_neg hInit]
    exact le_self_add

private theorem eventApprox_weaken {α : Type} {p q : PMF α} {e f : ℝ≥0∞}
    (h : EventApprox p q e) (hef : e ≤ f) : EventApprox p q f := by
  intro S
  constructor
  · exact (h S).1.trans (by gcongr)
  · exact (h S).2.trans (by gcongr)

private theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem guarded_tag_uniform_rate (P : Params) (c : ℕ) (hP : P.Valid c)
    (exponent : ℝ) :
    ∃ threshold : ℕ, ∀ lam ≥ threshold, ∀ N ≥ 1,
      EventApprox (iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)
        (iidVec (uniformZq (P.q lam N)) lam)
        (ENNReal.ofReal ((lam : ℝ) ^ (-exponent))) := by
  let k := ⌈exponent⌉₊
  obtain ⟨start,hstart⟩ := hP.2.2.2.2 k
  obtain ⟨start0,hstart0⟩ := hP.2.2.2.2 0
  refine ⟨max 2 (max start start0), ?_⟩
  intro lam hlam N hN
  have hlam2 : 2 ≤ lam := (le_max_left _ _).trans hlam
  have hlamR : (2 : ℝ) ≤ lam := by exact_mod_cast hlam2
  have hlPos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam N := by exact_mod_cast (hP.1 lam N hN).1.pos
  have hn := hstart lam ((le_max_left _ _).trans ((le_max_right _ _).trans hlam)) N hN
  have h0 := hstart0 lam ((le_max_right _ _).trans ((le_max_right _ _).trans hlam)) N hN
  simp only [pow_zero, one_mul] at h0
  have hBpos : 0 < 4*(P.B lam N : ℝ)+2 := by positivity
  have hGuard : 4*(P.B lam N : ℝ)+2 < P.q lam N := by
    have h := mul_lt_mul_of_pos_right (show (1 : ℝ) < lam by linarith) hBpos
    exact (by simpa only [one_mul] using h.trans_le h0)
  have he : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  have hPower := Real.rpow_pos_of_pos hlPos exponent
  have hRate : (lam : ℝ) * ((4*(P.B lam N : ℝ)+2)/P.q lam N) ≤ (lam : ℝ)^(-exponent) := by
    rw [Real.rpow_neg hlPos.le, ← one_div]
    apply (le_div_iff₀ hPower).mpr
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ hq).mpr
    rw [one_mul]
    calc
      _ ≤ ((lam : ℝ) * (4 * P.B lam N + 2)) * (lam : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (lam : ℝ)^k * lam * (4 * P.B lam N + 2) := by ring
      _ ≤ _ := hn
  refine eventApprox_weaken (iid_guarded_tag_event_gap (by exact_mod_cast hGuard) lam) ?_
  rw [← ENNReal.ofReal_natCast lam, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hRate

/-- Lemma 4.20 and its payload counterpart for the exact adaptive Hybrid 6 and
Hybrid 7. This is uniform over every admissible adversarial choice of population. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybridUniformVector P K sC H F G payload A lam
        (fun N => iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)) true).toReal -
        ((ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => iidVec (uniformZq (P.q lam N)) lam)) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro exponent _
  obtain ⟨threshold, h⟩ := guarded_tag_uniform_rate P c hP exponent
  refine ⟨threshold, ?_⟩
  intro lam hlam
  apply real_abs_le_of_probability_bounds _ _ (by positivity)
  · apply ppsHybridUniformVector_tag_gap
    exact h lam hlam
  · apply ppsHybridUniformVector_tag_gap
    intro N hN S
    have bound := h lam hlam N hN S
    exact ⟨bound.2, bound.1⟩

end PPSLattice

#print axioms solution
