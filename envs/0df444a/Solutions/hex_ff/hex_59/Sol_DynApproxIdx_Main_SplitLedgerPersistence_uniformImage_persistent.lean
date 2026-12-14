-- Prove2me | solution 1 for DynApproxIdx.Main.SplitLedgerPersistence.uniformImage_persistent
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T02:22:14.492161+00:00
-- url     : https://prove2.me/submissions/318ee5d7-e16c-4600-9dcb-efc6f0f54c7e

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_84.hex_40.Def_DynApproxIdx_Main_SplitLedgerImage
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers
import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery
import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
import Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
import Theorems.hex_fb.hex_05.Thm_DynApproxIdx_Main_native_good_combined_text_image
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_31.hex_37.Thm_DynApproxIdx_Main_native_preserve_fixed_scale_direct_query_invariant
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
/-!
Submission component: stability and schedule-parametric initialization of the split A/E image.
The proofs use imported Proved platform facts.  This is not an edit/query RunHandler,
not a standard-height non-vacuity witness, and not a UniformSupport theorem.
-/

/- BEGIN UniformSupportInterface: results/swarm/UniformSupportInterface.lean -/
section Flattened0

namespace DynApproxIdx.Main.FixedScaleInterface

open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (machine startPc endPc charge overhead widthD)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open NativeFixedScaleHandlers (Operations)

/-- Default exponent for the concrete closing interface.  The generic
`realizes_of_scaleSupport` below also permits every other exponent. -/
lemma recommendedK_pos (C₀ : ℕ) : 0 < recommendedK C₀ := by
  have h : (4 : ℝ) ≤ recommendedK C₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  linarith

lemma recommendedK_ge_C₀ (C₀ : ℕ) : (C₀ : ℝ) ≤ recommendedK C₀ :=
  le_max_left _ _

lemma recommendedK_ge_four (C₀ : ℕ) : (4 : ℝ) ≤ recommendedK C₀ :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma recommendedK_ge_overhead (C₀ : ℕ) :
    (overhead + 4 : ℝ) ≤ recommendedK C₀ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- The restriction on sequences gives the logarithm lower bound used by all
three sizing inequalities. -/
lemma k_le_logb_of_restricted {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) : (k : ℝ) ≤ Real.logb 2 s := by
  have hs : (2 : ℕ) ^ k ≤ s := hσ.2.1
  have hsreal : (2 : ℝ) ^ k ≤ (s : ℝ) := by exact_mod_cast hs
  have h := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ k) hsreal)
  simpa [Real.logb_pow] using h

lemma one_le_logb_of_restricted {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) : 1 ≤ Real.logb 2 s := by
  have h := k_le_logb_of_restricted hσ
  exact le_trans (by exact_mod_cast hk) h

lemma factorial_le_logb_pow {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    (Nat.factorial k : ℝ) ≤ (Real.logb 2 s) ^ k := by
  have hkL : (k : ℝ) ≤ Real.logb 2 s := k_le_logb_of_restricted hσ
  calc
    (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s) ^ k := by gcongr

/-- For `c = 2`, the fixed-scale factor is at least `2^k`, uniformly in the
operation sequence. -/
lemma two_pow_le_factor {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    (2 : ℝ) ^ k ≤ 2 ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := by
  have hfact := factorial_le_logb_pow hσ
  have hpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hfact (by positivity)

lemma one_le_factor {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    1 ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := by
  exact le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (two_pow_le_factor hσ)

/-- All three per-scale arithmetic conjuncts of `Realizes` follow from the
recommended constants. -/
lemma scale_arithmetic {k s : ℕ} {σ : List Op} (_hk : 1 ≤ k)
    (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    (C₀ : ℝ) * s ≤ recommendedK C₀ * s * F * L ^ exponent ∧
      4 ≤ recommendedK C₀ * L ^ exponent ∧
      (overhead + 4 : ℝ) ≤ (recommendedK C₀ * L ^ exponent) * F := by
  dsimp [exponent]
  have hF : 1 ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) := one_le_factor hσ
  have hK0 : 0 ≤ recommendedK C₀ := (recommendedK_pos C₀).le
  have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hks0 : 0 ≤ recommendedK C₀ * (s : ℝ) := mul_nonneg hK0 hs0
  refine ⟨?_, ?_, ?_⟩
  · simp only [pow_zero, mul_one]
    calc
      (C₀ : ℝ) * s ≤ recommendedK C₀ * s :=
        mul_le_mul_of_nonneg_right (recommendedK_ge_C₀ C₀) hs0
      _ = recommendedK C₀ * s * 1 := by ring
      _ ≤ recommendedK C₀ * s *
          ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left hF hks0
  · simpa using recommendedK_ge_four C₀
  · simp only [pow_zero, mul_one]
    calc
      (overhead + 4 : ℝ) ≤ recommendedK C₀ := recommendedK_ge_overhead C₀
      _ = recommendedK C₀ * 1 := by ring
      _ ≤ recommendedK C₀ *
          ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left hF hK0

/-- The exact probability requirement, isolated from both handlers. -/
theorem operations_of_support {c : ℝ} {e levels power : ℕ}
    {updates queries : ℕ → Program} {K : ℝ} {w k s : ℕ} {σ : List Op}
    {good : Set (ℕ → BitVec w)} {image : (ℕ → BitVec w) → Image w}
    (hroom : DispatchSupport levels power k s σ
      (K * s * (c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
        (Real.logb 2 s) ^ e) image)
    (hedit : EditSupport c e levels power updates queries K k s σ good image)
    (hquery : QuerySupport c e levels power updates queries K k s σ good image) :
    ∀ η i o v, σ[i]? = some o →
      Invariant (image η) σ k (startPc levels power) i v →
      Operations (machine levels power updates queries) η
        (Invariant (image η) σ k (startPc levels power))
        (startPc levels power) (endPc (startPc levels power))
        (endPc (startPc levels power) + (updates (endPc (startPc levels power))).length)
        k i o (textAt σ i)
        (K * s * (c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
          (Real.logb 2 s) ^ e)
        (K * ((c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) +
          queryCharge k σ i) * (Real.logb 2 s) ^ e) (η ∈ good) v := by
  intro η i o v hio hinv
  exact ⟨hroom η i o v hio hinv,
    fun hnot u hu => hedit η i o v hio hinv hnot u hu,
    fun κ pat ho hd u hu => hquery η i o v hio hinv κ pat ho hd u hu⟩

/-- The three arithmetic conjuncts at one scale. -/
theorem realizes_of_scaleSupport (c : ℝ) (e : ℕ) (b : ℝ)
    (levels power d₀ C₀ : ℕ) (updates queries : ℕ → Program) (K : ℝ) (d : ℕ)
    (hK : 0 < K) (hd₀ : d₀ ≤ d) (hwidth : 8 * (widthD + 1) ≤ d)
    (hCK : (C₀ : ℝ) ≤ K)
    (harith : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op),
      RestrictedSeq k s σ → ScaleArithmetic c e C₀ K k s)
    (hsupport : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op),
      RestrictedSeq k s σ → ∀ w : ℕ,
      d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ScaleSupport (w := w) c e b levels power updates queries K k s σ) :
    NativeFixedScaleHandlers.Realizes c e b levels power d₀ C₀
      updates queries K d := by
  refine ⟨hK, hd₀, hwidth, hCK, ?_⟩
  intro k hk s σ hσ w hw
  have ha := harith k hk s σ hσ
  rcases hsupport k hk s σ hσ w hw with
    ⟨good, image, hevent, hpersistent, hroom, hedit, hquery⟩
  rcases hpersistent with ⟨hstable, hinit⟩
  refine ⟨ha.1, ha.2.1, ha.2.2, good, image, hevent, hstable, hinit, ?_⟩
  exact operations_of_support hroom hedit hquery

/-- Specialize the generic reduction to the concrete arithmetic proved above. -/
theorem realizes_recommended_of_scaleSupport (b : ℝ)
    (levels power d₀ C₀ : ℕ) (updates queries : ℕ → Program)
    (hsupport : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op),
      RestrictedSeq k s σ → ∀ w : ℕ,
      recommendedD d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ScaleSupport (w := w) 2 exponent b levels power updates queries
        (recommendedK C₀) k s σ) :
    NativeFixedScaleHandlers.Realizes 2 exponent b levels power d₀ C₀
      updates queries (recommendedK C₀) (recommendedD d₀) := by
  apply realizes_of_scaleSupport 2 exponent b levels power d₀ C₀ updates queries
    (recommendedK C₀) (recommendedD d₀) (recommendedK_pos C₀)
    (le_max_left _ _) (le_max_right _ _) (recommendedK_ge_C₀ C₀)
  · intro k hk s σ hσ
    exact scale_arithmetic hk hσ C₀
  · exact hsupport

/-- The sole premise of the closing adapter: for each error exponent, choose
levels and programs and establish the event/image and the three per-scale
operation branches.  Constants and all space arithmetic are already supplied. -/
theorem uniformSupport_of_uniformResidual (h : UniformResidual) :
    NativeFixedScaleHandlers.UniformSupport := by
  refine ⟨2, by norm_num, exponent, ?_⟩
  intro b hb
  rcases h b hb with ⟨levels, power, hlevel⟩
  refine ⟨levels, power, ?_⟩
  intro d₀ C₀ hC₀
  rcases hlevel d₀ C₀ hC₀ with ⟨updates, queries, hsupport⟩
  exact ⟨updates, queries, recommendedK C₀, recommendedD d₀,
    realizes_recommended_of_scaleSupport b levels power d₀ C₀ updates queries hsupport⟩

/-- `OperationResult` is automatic outside the query case. -/
theorem operationResult_of_not_query {k : ℕ} {T : List ℕ} {o : Op} {out : List ℕ}
    (h : ∀ κ pat, o ≠ .qry κ pat) : NativeRestrictedTrace.OperationResult k T o out := by
  cases o <;> simp_all [NativeRestrictedTrace.OperationResult]

/-- Package the run data for a non-query.  Thus an edit implementation needs
only completion, first completion, space, the next invariant, output framing,
and its good-event time bound; its result correctness is definitional. -/
theorem editRunHandler_of_data {w : ℕ} (R : Program) (η : ℕ → BitVec w)
    (I : ℕ → Config w → Prop) (i k : ℕ) (T : List ℕ) (o : Op)
    (space budget : ℝ) (good : Prop) (u : Config w)
    (hnot : ∀ κ pat, o ≠ .qry κ pat) (cost : ℕ) (out : List ℕ)
    (hcomplete : IsCompleted R (run R η u cost))
    (hfirst : ∀ j < cost, ¬ IsCompleted R (run R η u j))
    (hspace : ∀ j ≤ cost, LeReal (usedCells (run R η u j)) space)
    (hinv : I (i + 1) (run R η u cost))
    (houtput : (run R η u cost).output = u.output ++ out)
    (htime : good → (cost : ℝ) ≤ budget) :
    RunHandler R η I i k T o space budget good u := by
  exact ⟨cost, out, hcomplete, hfirst, hspace, hinv, houtput,
    operationResult_of_not_query hnot, htime⟩

/-- Package one residual query run.  In contrast with an edit, exact output
correctness is the explicit `AnswerOK` premise. -/
theorem queryRunHandler_of_data {w : ℕ} (R : Program) (η : ℕ → BitVec w)
    (I : ℕ → Config w → Prop) (i k : ℕ) (T pat : List ℕ) (κ : QKind)
    (space budget : ℝ) (good : Prop) (u : Config w) (cost : ℕ) (out : List ℕ)
    (hcomplete : IsCompleted R (run R η u cost))
    (hfirst : ∀ j < cost, ¬ IsCompleted R (run R η u j))
    (hspace : ∀ j ≤ cost, LeReal (usedCells (run R η u j)) space)
    (hinv : I (i + 1) (run R η u cost))
    (houtput : (run R η u cost).output = u.output ++ out)
    (hanswer : AnswerOK k pat T out κ)
    (htime : good → (cost : ℝ) ≤ budget) :
    RunHandler R η I i k T (.qry κ pat) space budget good u := by
  exact ⟨cost, out, hcomplete, hfirst, hspace, hinv, houtput, hanswer, htime⟩

/-- A `RunHandler` can be retargeted to any larger time allowance. -/
theorem runHandler_mono_budget {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {I : ℕ → Config w → Prop} {i k : ℕ} {T : List ℕ} {o : Op}
    {space budget budget' : ℝ} {good : Prop} {u : Config w}
    (h : RunHandler R η I i k T o space budget good u)
    (hbudget : budget ≤ budget') :
    RunHandler R η I i k T o space budget' good u := by
  rcases h with ⟨cost, out, hcomplete, hfirst, hspace, hinv, houtput, hresult, htime⟩
  exact ⟨cost, out, hcomplete, hfirst, hspace, hinv, houtput, hresult,
    fun hg => le_trans (htime hg) hbudget⟩

end DynApproxIdx.Main.FixedScaleInterface

#print axioms DynApproxIdx.Main.FixedScaleInterface.scale_arithmetic
#print axioms DynApproxIdx.Main.FixedScaleInterface.operations_of_support
#print axioms DynApproxIdx.Main.FixedScaleInterface.realizes_of_scaleSupport
#print axioms DynApproxIdx.Main.FixedScaleInterface.uniformSupport_of_uniformResidual
#print axioms DynApproxIdx.Main.FixedScaleInterface.editRunHandler_of_data
#print axioms DynApproxIdx.Main.FixedScaleInterface.queryRunHandler_of_data
#print axioms DynApproxIdx.Main.FixedScaleInterface.runHandler_mono_budget
end Flattened0
/- END UniformSupportInterface -/

/- BEGIN M4Image: results/swarm/integration/M4Image.lean -/
section Flattened1

namespace DynApproxIdx.Main

namespace NativeGoodHandlerCoreGlue

open DynBrooks
open NativeNumericFormation (Pass)

/-- The good-mode image the open leaf needs: the project's combined good-mode image
(raw text + parse hierarchy + global name dictionary) with the fallback flag pinned to zero.

No existing image constrains `flagCell`, so the leaf's conjunct
`goodImage … → (m flagCell).toNat = 0` has to be built in at this level. -/
def GoodImage (w sc M X E N C D H U σ B : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (es : List Op) (ts : List ℕ)
    (coins : ℕ) (m : ℕ → BitVec w) : Prop :=
  NativeGoodCombinedTextImage.Image w sc M X E N C D H U σ B ops arenas es ts coins m ∧
    (m NativeRejectedHardQuery.flagCell).toNat = 0

/-- The flag conjunct of the leaf, discharged by construction. -/
theorem GoodImage.flag {w sc M X E N C D H U σ B : ℕ} {ops : ℕ → FragmentPass}
    {arenas : Pass → NativeMeasuredSplice.Arena} {es : List Op} {ts : List ℕ} {coins : ℕ}
    {m : ℕ → BitVec w} (h : GoodImage w sc M X E N C D H U σ B ops arenas es ts coins m) :
    (m NativeRejectedHardQuery.flagCell).toNat = 0 := h.2

/-- Stability of the pinned image under the fixed-scale memory frame: this is the `Stable`
hypothesis the leaf needs, obtained from the proved combined-image stability. -/
theorem GoodImage.stable {w sc M X E N C D H U σ B : ℕ} {ops : ℕ → FragmentPass}
    {arenas : Pass → NativeMeasuredSplice.Arena} {es : List Op} {ts : List ℕ} {coins : ℕ}
    {a b : ℕ → BitVec w}
    (h : GoodImage w sc M X E N C D H U σ B ops arenas es ts coins a)
    (hframe : ∀ j, 128 ≤ j → j ≠ FixedScaleController.header + 2 → b j = a j) :
    GoodImage w sc M X E N C D H U σ B ops arenas es ts coins b := by
  refine ⟨?_, ?_⟩
  · exact native_good_combined_text_image.1 w sc M X E N C D H U σ B ops arenas es ts coins a b h.1 hframe
  · have hge : 128 ≤ NativeRejectedHardQuery.flagCell := by decide
    have hne : NativeRejectedHardQuery.flagCell ≠ FixedScaleController.header + 2 := by decide
    rw [hframe NativeRejectedHardQuery.flagCell hge hne]
    exact h.2

/-- The leaf's `Stable` hypothesis, in the exact shape `HandlerRealizes` quantifies over:
once the image parameters are fixed, the pinned image is a `NativeDirectFixedScaleInvariant.Image`
and `GoodImage.stable` is its `Stable` instance. -/
theorem stable_instance (w sc M X E N C D H U σ B : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    NativeDirectFixedScaleInvariant.Stable
      (fun (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w) =>
        GoodImage w sc M X E N C D H U σ B ops arenas es ts coins m) := by
  intro es ts coins a b h hframe
  exact GoodImage.stable h hframe

end NativeGoodHandlerCoreGlue
end DynApproxIdx.Main

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open NativeNumericFormation (Pass)
open FixedScaleController (directory levels arenaSize firstSource)
open RangeTree.RAM (cap)

/-- The alternating run/half-compression schedule expected by fixed-scale initialization. -/
def alternatingOps (j : ℕ) : FragmentPass := if j % 2 = 0 then .runs else .half ∅

@[simp] theorem alternatingOps_kind (j : ℕ) :
    NativeParseInfo.kind (alternatingOps j) = if j % 2 = 0 then .runs else .pairs := by
  unfold alternatingOps
  split <;> rfl

/-- A global-dictionary alphabet parameter chosen large enough for `cap` to dominate every
fixed-scale initialization layout expression. It also dominates the fallback capacity `sc`. -/
theorem clog_two_le_self (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.le_of_lt Nat.lt_two_pow_self)

/-- The first-free-source cursor is below the arena, regardless of scale and power. -/
theorem firstSource_le_arenaSize (b power scale : ℕ) :
    firstSource b scale ≤ arenaSize b power scale := by
  have hclog := clog_two_le_self scale
  calc
    firstSource b scale = 160 + 5 * (2 * (3 * ((b + 16) * Nat.clog 2 scale))) + 32 := by
      rfl
    _ ≤ 256 + 60 * (b + 16) * scale := by nlinarith
    _ ≤ (256 + 60 * (b + 16) * scale) * (scale + 3) ^ power :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ = arenaSize b power scale := by rfl

theorem oneHundredTwentyEight_le_arenaSize (b power scale : ℕ) :
    128 ≤ arenaSize b power scale := by
  calc
    128 ≤ 256 + 60 * (b + 16) * scale := by omega
    _ ≤ (256 + 60 * (b + 16) * scale) * (scale + 3) ^ power :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ = arenaSize b power scale := by rfl

/-- The eighth-power word range strictly dominates its alphabet parameter. -/
theorem lt_cap_self (n : ℕ) : n < cap n := by
  unfold cap
  calc
    n < n + 3 := by omega
    _ = (n + 3) ^ 1 := by simp
    _ ≤ (n + 3) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

/-- The standard initialized good image, with all side conditions of `InitSpec` discharged.
The transparent parameters are `U`, `H`, `A := initAlphabet sc U H`, `R := cap A`, `B := U`,
and `jobs := 67 * U`. In particular this has exactly the two hypotheses in the leaf's
initialization conjunct. -/
theorem GoodImage.initialized (w sc M X E N C b power k scale : ℕ) (z : Config w)
    (hinit : FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (initConfig w [k, scale]))
      (FixedScaleController.observe z))
    (hcoin : z.coinPos = 0) :
    let U := arenaSize b power scale
    let H := levels b scale
    let A := initAlphabet sc U H
    GoodImage w sc M X E N C directory H U A U alternatingOps
      (NativeParseLevelsInit.arenas (cap A) U (67 * U) U H) [] [] 0 z.mem := by
  dsimp only
  let U := arenaSize b power scale
  let H := levels b scale
  let A := initAlphabet sc U H
  have hU : 128 ≤ U := oneHundredTwentyEight_le_arenaSize b power scale
  have hsource : firstSource b scale ≤ U := firstSource_le_arenaSize b power scale
  have hsourceFloor : 160 ≤ firstSource b scale := by
    unfold firstSource directory levels FixedScaleController.rounds
    omega
  have hA : A < cap A := lt_cap_self A
  have hB : U < cap A := by
    apply lt_of_le_of_lt _ hA
    dsimp [A, initAlphabet]
    omega
  have hjobs : 66 * U + 32 ≤ 67 * U := by omega
  have hjobsCap : 67 * U + U + 1 < cap A := by
    apply lt_of_le_of_lt _ hA
    dsimp [A, initAlphabet]
    omega
  have hHCap : H + 1 < cap A := by
    apply lt_of_le_of_lt _ hA
    dsimp [A, initAlphabet]
    omega
  have hlayoutCap : (71 + H) * U < cap A := by
    apply lt_of_le_of_lt _ hA
    dsimp [A, initAlphabet]
    omega
  have hzero : ∀ i, (FixedScaleController.observe (initConfig w [k, scale])).mem i = 0 := by
    intro i
    rfl
  have himage := native_good_combined_text_image.2 w sc M X E N C b power k scale
    (cap A) U (67 * U) A alternatingOps z hinit hzero alternatingOps_kind hB hU hjobs
    hjobsCap hHCap hsource hsourceFloor hlayoutCap hcoin rfl
  refine ⟨himage, ?_⟩
  exact himage.1.1.1.1

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open FixedScaleController (directory levels arenaSize)
open NativeDirectFixedScaleInvariant (Stable)
open NativeRejectedHardQuery (flagCell)
open RangeTree.RAM (cap)

/-- All three `goodImage` conjuncts of the leaf, for the standard initialized image.
The quantification over tapes is intentionally vacuous because this image is tape-independent. -/
theorem GoodImage.leaf_triple (w sc M X E N C b power k scale : ℕ) :
    let U := arenaSize b power scale
    let H := levels b scale
    let A := initAlphabet sc U H
    let image : NativeDirectFixedScaleInvariant.Image w :=
      GoodImage w sc M X E N C directory H U A U alternatingOps
        (NativeParseLevelsInit.arenas (cap A) U (67 * U) U H)
    (∀ _η : ℕ → BitVec w, Stable image) ∧
    (∀ (_η : ℕ → BitVec w) z,
      FixedScaleController.Initialized b power k scale
        (FixedScaleController.observe (initConfig w [k, scale]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → image [] [] 0 z.mem) ∧
    (∀ (_η : ℕ → BitVec w) es ts coins m, image es ts coins m → (m flagCell).toNat = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro η
    exact stable_instance w sc M X E N C directory (levels b scale) (arenaSize b power scale)
      (initAlphabet sc (arenaSize b power scale) (levels b scale)) (arenaSize b power scale)
      alternatingOps
      (NativeParseLevelsInit.arenas
        (cap (initAlphabet sc (arenaSize b power scale) (levels b scale)))
        (arenaSize b power scale) (67 * arenaSize b power scale)
        (arenaSize b power scale) (levels b scale))
  · intro η z hinit hcoin
    exact GoodImage.initialized w sc M X E N C b power k scale z hinit hcoin
  · intro η es ts coins m h
    exact GoodImage.flag h

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open FixedScaleController (directory levels arenaSize)
open NativeDirectFixedScaleInvariant (Image Stable)
open RangeTree.RAM (cap)

/-- The image family used for the sound fixed-scale handler node.  It is deliberately
independent of the coin tape; the tape argument of `Image` is the machine's coin position,
not a tape of random bits. -/
def UniformImage (w sc M X E N C nlevels power scale : ℕ) :
    (ℕ → BitVec w) → Image w :=
  let U := arenaSize nlevels power scale
  let H := levels nlevels scale
  let A := initAlphabet sc U H
  fun _η => GoodImage w sc M X E N C directory H U A U alternatingOps
    (NativeParseLevelsInit.arenas (cap A) U (67 * U) U H)

/-- Exactly the two image obligations of `NativeFixedScaleHandlers.Realizes`, for the
standard initialized pinned image.  The parameters `sc M X E N C` remain explicit:
these results make no claim that an arbitrary choice supports either residual handler. -/
theorem UniformImage.stable_and_initialized
    (w sc M X E N C nlevels power k scale : ℕ) :
    let image := UniformImage w sc M X E N C nlevels power scale
    (∀ η, Stable (image η)) ∧
    (∀ η z, FixedScaleController.Initialized nlevels power k scale
      (FixedScaleController.observe (initConfig w [k, scale]))
      (FixedScaleController.observe z) →
      z.coinPos = 0 → image η [] [] 0 z.mem) := by
  dsimp only [UniformImage]
  refine ⟨?_, ?_⟩
  · intro η
    exact stable_instance w sc M X E N C directory (levels nlevels scale)
      (arenaSize nlevels power scale)
      (initAlphabet sc (arenaSize nlevels power scale) (levels nlevels scale))
      (arenaSize nlevels power scale) alternatingOps
      (NativeParseLevelsInit.arenas
        (cap (initAlphabet sc (arenaSize nlevels power scale) (levels nlevels scale)))
        (arenaSize nlevels power scale) (67 * arenaSize nlevels power scale)
        (arenaSize nlevels power scale) (levels nlevels scale))
  · intro η z hinit hcoin
    exact GoodImage.initialized w sc M X E N C nlevels power k scale z hinit hcoin

/-- Existential form, matching the `∃ good, image` nesting in the live theorem. -/
theorem exists_uniform_image (w sc M X E N C nlevels power k scale : ℕ) :
    ∃ image : (ℕ → BitVec w) → Image w,
      (∀ η, Stable (image η)) ∧
      (∀ η z, FixedScaleController.Initialized nlevels power k scale
        (FixedScaleController.observe (initConfig w [k, scale]))
        (FixedScaleController.observe z) →
        z.coinPos = 0 → image η [] [] 0 z.mem) := by
  refine ⟨UniformImage w sc M X E N C nlevels power scale, ?_⟩
  exact UniformImage.stable_and_initialized w sc M X E N C nlevels power k scale

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open NativeDirectFixedScaleInvariant (Invariant)

/-- Reset only the controller fields which `Invariant` states separately; the initialized
memory (and in particular its header) and zero coin cursor are retained. -/
def entryConfig {w : ℕ} (entry : ℕ) (z : Config w) : Config w :=
  { z with pc := entry, input := [] }

/-- The pinned initialized image gives the full invariant at operation zero, for every
restricted sequence and every tape, after setting the separate pc/input fields. -/
theorem UniformImage.invariant_initialized
    (w sc M X E N C nlevels power k scale entry : ℕ)
    (σ : List Op) (η : ℕ → BitVec w) (z : Config w)
    (hinit : FixedScaleController.Initialized nlevels power k scale
      (FixedScaleController.observe (initConfig w [k, scale]))
      (FixedScaleController.observe z))
    (hcoin : z.coinPos = 0) :
    Invariant (UniformImage w sc M X E N C nlevels power scale η)
      σ k entry 0 (entryConfig entry z) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hheader := hinit.2.2.1
    have h0 := hheader (0 : Fin 13)
    have h2 := hheader (2 : Fin 13)
    have h3 := hheader (3 : Fin 13)
    norm_num [FixedScaleController.headerAt, FixedScaleController.headerWords,
      FixedScaleController.observe] at h0 h2 h3
    exact ⟨h0, h3, h2⟩
  · have himage :=
      (UniformImage.stable_and_initialized w sc M X E N C nlevels power k scale).2
        η z hinit hcoin
    simpa [entryConfig, NativeDirectFixedScaleInvariant.editHistory, textAt, hcoin] using himage

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main


end DynApproxIdx.Main

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open FixedScaleDispatch (charge overhead)
open NativeDirectFixedScaleInvariant (Invariant)
open NativeFixedScaleHandlers (Operations)

/-- Combine residual operations with the proved direct-query transition.  The pinned
image supplies exactly the stability required by the direct invariant theorem. -/
theorem UniformImage.handlers_of_operations
    (w sc M X E N C nlevels power scale : ℕ)
    (R : Program) (η : ℕ → BitVec w) (σ : List Op)
    (k entry upd hard i : ℕ) (o : Op)
    (K L F space : ℝ) (e : ℕ) (good : Prop) (v : Config w)
    (hidx : σ[i]? = some o)
    (hInv : Invariant (UniformImage w sc M X E N C nlevels power scale η)
      σ k entry i v)
    (h4 : (4 : ℝ) ≤ K * L ^ e)
    (hCF : (overhead + 4 : ℝ) ≤ (K * L ^ e) * F)
    (hOps : Operations R η
      (Invariant (UniformImage w sc M X E N C nlevels power scale η) σ k entry)
      entry upd hard k i o (textAt σ i) space
      (K * (F + queryCharge k σ i) * L ^ e) good v) :
    NativeAssembleCoinFixedScale.Handlers R η
      (Invariant (UniformImage w sc M X E N C nlevels power scale η) σ k entry)
      entry upd hard k i o (textAt σ i) space
      (K * (F + queryCharge k σ i) * L ^ e) good v := by
  refine { update := hOps.edit, query := hOps.query, direct := ?_ }
  rintro κ pat count rfl hd u hhand
  have hstable :=
    (UniformImage.stable_and_initialized w sc M X E N C nlevels power k scale).1 η
  have h := native_preserve_fixed_scale_direct_query_invariant
    w (UniformImage w sc M X E N C nlevels power scale η)
    σ k entry upd hard i κ pat count space F (K * L ^ e) v u
    hstable hidx hd hInv hhand h4 hCF
  refine ⟨h.1, fun _ => ?_⟩
  calc
    (overhead + 4 * charge k (textAt σ i).length (.qry κ pat) : ℝ) ≤
        (K * L ^ e) * (F + queryCharge k σ i) := h.2
    _ = K * (F + queryCharge k σ i) * L ^ e := by ring

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue
end Flattened1
/- END M4Image -/

/- BEGIN DispatchSupport: results/swarm/DispatchSupport.lean -/
section Flattened2

namespace DynApproxIdx.Main

open DynBrooks
open FixedScaleDispatch (overhead)
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (editHistory Image Invariant)
open NativeFallbackImage (windows)
open NativeFallbackLedger (FallbackAt counted)
open NativeGoodHandlerCoreGlue (GoodImage UniformImage)
open NativeRejectedHardQuery (flagCell)

/-- Independent proof of the platform's `NativeCellCountFrame.Spec`
(`native_count_cells_by_frame` is also `Proved` on the platform, UUID
7bfbf8a2-c846-5edc-bc33-b23a07768583).  This proof uses only set cardinality,
so the dispatch development below has no statement-stub dependency. -/
theorem native_count_cells_by_frame : NativeCellCountFrame.Spec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w m n A S h
    unfold cellsIn
    calc
      {a | a ∈ A ∧ n a ≠ 0}.encard
        ≤ ({a | a ∈ A ∧ m a ≠ 0} ∪ (S : Set ℕ)).encard := by
          apply Set.encard_le_encard
          intro a ha
          change a ∈ A ∧ n a ≠ 0 at ha
          by_cases hSa : a ∈ S
          · exact Or.inr hSa
          · apply Or.inl
            refine ⟨ha.1, ?_⟩
            rw [← h a hSa]
            exact ha.2
      _ ≤ {a | a ∈ A ∧ m a ≠ 0}.encard + ((S : Set ℕ)).encard :=
        Set.encard_union_le _ _
      _ = {a | a ∈ A ∧ m a ≠ 0}.encard + (S.card : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
  · intro w m A
    let SA : Set ℕ := {a | a ∈ A ∧ m a ≠ 0}
    let SA' : Set ℕ := {a | a ∈ Aᶜ ∧ m a ≠ 0}
    have hdis : Disjoint SA SA' := by
      apply Set.disjoint_left.mpr
      intro a ha hb
      exact hb.1 ha.1
    unfold cellsIn
    calc
      {a | m a ≠ 0}.encard = (SA ∪ SA').encard := by
        congr 1
        ext a
        simp only [SA, SA', Set.mem_union, Set.mem_setOf_eq]
        by_cases ha : a ∈ A <;> simp [ha]
      _ = SA.encard + SA'.encard := Set.encard_union_eq hdis
      _ = {a | a ∈ A ∧ m a ≠ 0}.encard + {a | a ∈ Aᶜ ∧ m a ≠ 0}.encard := rfl
  · intro w m n A h
    unfold cellsIn
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      rw [← h a ha]
      exact hn
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      rw [h a ha]
      exact hn
  · intro w m A
    unfold cellsIn
    calc
      {a | a ∈ (A : Set ℕ) ∧ m a ≠ 0}.encard ≤ ((A : Set ℕ)).encard := by
        apply Set.encard_le_encard
        intro a ha
        exact ha.1
      _ = (A.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard A

namespace DispatchBound

/-- Monotonicity of the finite real-valued cell bound. -/
theorem leReal_mono {x y : ℕ∞} {space : ℝ} (hxy : x ≤ y) (hy : LeReal y space) :
    LeReal x space := by
  rcases hy with ⟨m, hym, hm⟩
  rw [hym] at hxy
  rcases ENat.le_natCast_iff.mp hxy with ⟨n, hn, hnm⟩
  refine ⟨n, hn, ?_⟩
  exact (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)).trans hm

/-- A finite interval for the two text windows and the eight-cell raw-search
workspace occurring in a fallback ledger. -/
theorem windows_card_le (U inv M : ℕ) :
    (windows U inv M).card ≤ 2 * M + 8 := by
  unfold windows
  calc
    (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M) ∪
        NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card
      ≤ (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card :=
      Finset.card_union_le _ _
    _ ≤ ((Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M)).card +
        (Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card) +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * M + 8 := by
      simp [NativeRawSearchSpace.workspace]
      omega

/-- The complement of the ledger's counted set consists of the 128 registers,
the operation counter, and the two windows plus the eight-cell workspace. -/
theorem counted_compl (U inv M : ℕ) :
    (counted U inv M)ᶜ =
      (((Finset.range 128 ∪ {header + 2}) ∪ windows U inv M : Finset ℕ) : Set ℕ) := by
  ext j
  simp only [NativeFallbackLedger.counted, Set.mem_compl_iff, Set.mem_setOf_eq,
    Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
    not_and, Classical.not_not]
  constructor
  · intro h
    by_cases hj : j = header + 2
    · exact Or.inl (Or.inr hj)
    by_cases h128 : j < 128
    · exact Or.inl (Or.inl h128)
    · exact Or.inr (h (Nat.le_of_not_gt h128) hj)
  · intro h hge hne
    rcases h with (hlt | heq) | hw
    · exact (Nat.not_le_of_lt hlt hge).elim
    · exact (hne heq).elim
    · exact hw

/-- The complete nonzero-cell bound carried by a fallback ledger.  The constant
`137 = 128 + 1 + 8` accounts for registers, the operation counter and the raw
workspace; the two text windows contribute `2*M`. -/
theorem nonzeroCells_le_of_fallbackAt {w sc M X E N C n : ℕ}
    {T : List ℕ} {m : ℕ → BitVec w}
    (h : FallbackAt sc M X E N C n T m) :
    {a | m a ≠ 0}.encard ≤ ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  rcases h with ⟨U, inv, B, top, t, L, old, hlive, hn, hnonempty, hnames,
    hB, hM, hroom, hcells, hgrowth, hedit, hquery⟩
  let S : Finset ℕ := (Finset.range 128 ∪ {header + 2}) ∪ windows U inv M
  have hcompl : (counted U inv M)ᶜ = (S : Set ℕ) := counted_compl U inv M
  have hScard : S.card ≤ 2 * M + 137 := by
    calc
      S.card ≤ (Finset.range 128 ∪ {header + 2}).card + (windows U inv M).card :=
        Finset.card_union_le _ _
      _ ≤ ((Finset.range 128).card + ({header + 2} : Finset ℕ).card) +
          (windows U inv M).card := by
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (128 + 1) + (2 * M + 8) := by
        have hw := windows_card_le U inv M
        simp only [Finset.card_range, Finset.card_singleton]
        omega
      _ = 2 * M + 137 := by omega
  have hsplit : {a | m a ≠ 0}.encard =
      cellsIn m (counted U inv M) + cellsIn m (counted U inv M)ᶜ :=
    native_count_cells_by_frame.2.1 w m (counted U inv M)
  have houtside : cellsIn m (counted U inv M)ᶜ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by
    calc
      cellsIn m (counted U inv M)ᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) := native_count_cells_by_frame.2.2.2 w m S
      _ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by exact_mod_cast hScard
  rw [hsplit]
  calc
    cellsIn m (counted U inv M) + cellsIn m (counted U inv M)ᶜ
      ≤ ((X + n * E : ℕ) : ℕ∞) + ((2 * M + 137 : ℕ) : ℕ∞) :=
      add_le_add hcells houtside
    _ = ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) :=
      (Nat.cast_add (X + n * E) (2 * M + 137)).symm

/-- Resetting the fallback flag cannot increase a cell count when the old flag
was already zero. -/
theorem nonzeroCells_le_update_flag {w : ℕ} (m : ℕ → BitVec w)
    (hzero : m flagCell = 0) :
    {a | m a ≠ 0}.encard ≤
      {a | Function.update m flagCell 1 a ≠ 0}.encard := by
  apply Set.encard_le_encard
  intro a ha
  change m a ≠ 0 at ha
  change Function.update m flagCell 1 a ≠ 0
  by_cases haf : a = flagCell
  · subst a
    simp [hzero] at ha
  · simpa [Function.update_of_ne haf] using ha

/-- Real room above a ledger, using its own edit count as the allocation cap. -/
theorem leReal_add_overhead_of_fallbackAt {w sc M X E N C n : ℕ}
    {T : List ℕ} {v : Config w} {space : ℝ}
    (hflag : v.mem flagCell = 0)
    (h : FallbackAt sc M X E N C n T (Function.update v.mem flagCell 1))
    (hspace : ((X + n * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤ space) :
    LeReal (usedCells v + overhead) space := by
  have hu := nonzeroCells_le_update_flag v.mem hflag
  have hc := nonzeroCells_le_of_fallbackAt h
  have hnat : ((X + n * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤ space := hspace
  have htop : LeReal
      (((X + n * E + (2 * M + 137) + overhead : ℕ) : ℕ∞) : ℕ∞) space :=
    ⟨X + n * E + (2 * M + 137) + overhead, rfl, hnat⟩
  apply leReal_mono (y := ((X + n * E + (2 * M + 137) + overhead : ℕ) : ℕ∞)) ?_ htop
  change {a | v.mem a ≠ 0}.encard + (overhead : ℕ∞) ≤ _
  calc
    {a | v.mem a ≠ 0}.encard + (overhead : ℕ∞)
      ≤ {a | Function.update v.mem flagCell 1 a ≠ 0}.encard + (overhead : ℕ∞) :=
      add_le_add hu (le_refl _)
    _ ≤ ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) + (overhead : ℕ∞) :=
      add_le_add hc (le_refl _)
    _ = ((X + n * E + (2 * M + 137) + overhead : ℕ) : ℕ∞) :=
      (Nat.cast_add (X + n * E + (2 * M + 137)) overhead).symm

/-- The two cases of dispatch room.  At zero edit history `GoodImage` supplies
no `FallbackAt`; at nonempty history it does. -/
def EmptyHistoryDispatch (levels power : ℕ) {w : ℕ} (k s : ℕ) (σ : List Op)
    (space : ℝ) (image : (ℕ → BitVec w) → Image w) : Prop :=
  ∀ η i o v, σ[i]? = some o →
    Invariant (image η) σ k (FixedScaleDispatch.startPc levels power) i v →
    editHistory σ i = [] → LeReal (usedCells v + overhead) space

def NonemptyHistoryDispatch (levels power : ℕ) {w : ℕ} (k s : ℕ) (σ : List Op)
    (space : ℝ) (image : (ℕ → BitVec w) → Image w) : Prop :=
  ∀ η i o v, σ[i]? = some o →
    Invariant (image η) σ k (FixedScaleDispatch.startPc levels power) i v →
    editHistory σ i ≠ [] → LeReal (usedCells v + overhead) space

/-- Exact, empty-history-aware reformulation of the interface's only dispatch
obligation. -/
theorem dispatchSupport_iff_empty_and_nonempty (levels power : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (space : ℝ) (image : (ℕ → BitVec w) → Image w) :
    FixedScaleInterface.DispatchSupport levels power k s σ space image ↔
      EmptyHistoryDispatch levels power k s σ space image ∧
      NonemptyHistoryDispatch levels power k s σ space image := by
  constructor
  · intro h
    exact ⟨fun η i o v hidx hinv _ => h η i o v hidx hinv,
      fun η i o v hidx hinv _ => h η i o v hidx hinv⟩
  · rintro ⟨hempty, hnonempty⟩ η i o v hidx hinv
    by_cases he : editHistory σ i = []
    · exact hempty η i o v hidx hinv he
    · exact hnonempty η i o v hidx hinv he

/-- The edit count at any prefix is at most the chosen sequence-length cap. -/
theorem editHistory_length_le (σ : List Op) (i : ℕ) :
    (editHistory σ i).length ≤ σ.length := by
  calc
    (editHistory σ i).length ≤ (σ.take i).length := List.length_filter_le _ _
    _ = min i σ.length := by simp
    _ ≤ σ.length := min_le_right _ _

/-- The nonempty-history component of `DispatchSupport`, completely reduced to
an allocation inequality.  No edit or query execution theorem is used. -/
theorem nonemptyHistoryDispatch_uniformImage
    {w levels power k s : ℕ} (σ : List Op) (sc M X E N C : ℕ) (space : ℝ)
    (hN : ∀ i, (editHistory σ i).length ≤ N)
    (hspace : ((X + N * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤ space) :
    NonemptyHistoryDispatch levels power k s σ space
      (UniformImage w sc M X E N C levels power s) := by
  intro η i o v _hidx hinv he
  have hgood := hinv.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hgood.2
  have hledger : FallbackAt sc M X E N C (editHistory σ i).length (textAt σ i)
      (Function.update v.mem flagCell 1) := hgood.1.1.1.1.2.2 he
  apply leReal_add_overhead_of_fallbackAt hflag hledger
  have hn : (editHistory σ i).length * E ≤ N * E :=
    Nat.mul_le_mul_right E (hN i)
  have hnat : X + (editHistory σ i).length * E + (2 * M + 137) + overhead ≤
      X + N * E + (2 * M + 137) + overhead := by omega
  have hcast :
      ((X + (editHistory σ i).length * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤
        ((X + N * E + (2 * M + 137) + overhead : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans hspace

/-- Close all of `DispatchSupport` from exactly the unavoidable empty-history
component and the old window/growth allocation, minus the obsolete `C` term. -/
theorem dispatchSupport_uniformImage
    {w levels power k s : ℕ} (σ : List Op) (sc M X E N C : ℕ) (space : ℝ)
    (hempty : EmptyHistoryDispatch levels power k s σ space
      (UniformImage w sc M X E N C levels power s))
    (hN : ∀ i, (editHistory σ i).length ≤ N)
    (hspace : ((X + N * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport levels power k s σ space
      (UniformImage w sc M X E N C levels power s) :=
  (dispatchSupport_iff_empty_and_nonempty levels power k s σ space _).2
    ⟨hempty, nonemptyHistoryDispatch_uniformImage σ sc M X E N C space hN hspace⟩

/-- Canonical cap `N = |σ|`: no separate edit-count hypothesis remains. -/
theorem dispatchSupport_uniformImage_sequence_length
    {w levels power k s : ℕ} (σ : List Op) (sc M X E C : ℕ) (space : ℝ)
    (hempty : EmptyHistoryDispatch levels power k s σ space
      (UniformImage w sc M X E σ.length C levels power s))
    (hspace : ((X + σ.length * E + (2 * M + 137) + overhead : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport levels power k s σ space
      (UniformImage w sc M X E σ.length C levels power s) :=
  dispatchSupport_uniformImage σ sc M X E σ.length C space hempty
    (editHistory_length_le σ) hspace

end DispatchBound
end DynApproxIdx.Main

#print axioms DynApproxIdx.Main.DispatchBound.nonzeroCells_le_of_fallbackAt
#print axioms DynApproxIdx.Main.DispatchBound.leReal_add_overhead_of_fallbackAt
#print axioms DynApproxIdx.Main.DispatchBound.dispatchSupport_iff_empty_and_nonempty
#print axioms DynApproxIdx.Main.DispatchBound.nonemptyHistoryDispatch_uniformImage
#print axioms DynApproxIdx.Main.DispatchBound.dispatchSupport_uniformImage_sequence_length
end Flattened2
/- END DispatchSupport -/

/- BEGIN UsedCellsBound: results/swarm/leanimage/UsedCellsBound.lean -/
section Flattened3

namespace DynApproxIdx.Main.Wave6Cells

open DynBrooks
open FixedScaleController (header directory)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open FixedScaleInterface

/-- Add the bound to an arbitrary semantic image. -/
def WithFrameCellBound {w : ℕ} (B : ℕ) (image : Image w) : Image w :=
  fun es ts coins m => image es ts coins m ∧ FrameCellBound B m

theorem frameCells_eq_of_frame {w : ℕ} {a b : ℕ → BitVec w}
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    cellsIn b frameRegion = cellsIn a frameRegion := by
  apply DynApproxIdx.Main.native_count_cells_by_frame.2.2.1
  intro j hj
  exact hframe j hj.1 hj.2

theorem frameCellBound_stable {w : ℕ} (B : ℕ) :
    Stable (fun (_es : List Op) (_ts : List ℕ) (_coins : ℕ) (m : ℕ → BitVec w) =>
      FrameCellBound B m) := by
  intro es ts coins a b h hframe
  unfold FrameCellBound at h ⊢
  rw [frameCells_eq_of_frame hframe]
  exact h

theorem withFrameCellBound_stable {w : ℕ} (B : ℕ) {image : Image w}
    (hstable : Stable image) : Stable (WithFrameCellBound B image) := by
  intro es ts coins a b h hframe
  exact ⟨hstable es ts coins a b h.1 hframe,
    frameCellBound_stable B es ts coins a b h.2 hframe⟩

theorem frameRegion_compl :
    frameRegionᶜ =
      (((Finset.range 128 ∪ {header + 2}) : Finset ℕ) : Set ℕ) := by
  ext a
  simp only [frameRegion, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_coe,
    Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_and,
    Classical.not_not]
  constructor
  · intro h
    by_cases h128 : a < 128
    · exact Or.inl h128
    · exact Or.inr (h (Nat.le_of_not_gt h128))
  · intro h h128
    rcases h with hlt | heq
    · exact (Nat.not_le_of_lt hlt h128).elim
    · exact heq

/-- The complete nonzero-cell count is the frame-independent count plus at
most 129 controller cells. -/
theorem encard_le_of_frameCellBound {w : ℕ} {B : ℕ} {m : ℕ → BitVec w}
    (h : FrameCellBound B m) :
    {a | m a ≠ 0}.encard ≤ ((B + 129 : ℕ) : ℕ∞) := by
  let S : Finset ℕ := Finset.range 128 ∪ {header + 2}
  have hcompl : frameRegionᶜ = (S : Set ℕ) := frameRegion_compl
  have houtside : cellsIn m frameRegionᶜ ≤ ((129 : ℕ) : ℕ∞) := by
    calc
      cellsIn m frameRegionᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) :=
        DynApproxIdx.Main.native_count_cells_by_frame.2.2.2 w m S
      _ = ((129 : ℕ) : ℕ∞) := by simp [S, header]
  rw [DynApproxIdx.Main.native_count_cells_by_frame.2.1 w m frameRegion]
  calc
    cellsIn m frameRegion + cellsIn m frameRegionᶜ ≤
        (B : ℕ∞) + (129 : ℕ∞) := add_le_add h houtside
    _ = ((B + 129 : ℕ) : ℕ∞) := by norm_cast

theorem usedCells_le_of_frameCellBound {w : ℕ} {B : ℕ} {v : Config w}
    (h : FrameCellBound B v.mem) : usedCells v ≤ ((B + 129 : ℕ) : ℕ∞) :=
  encard_le_of_frameCellBound h

/-- A global frame-cell bound is exactly sufficient for dispatcher room. -/
theorem dispatchSupport_of_withFrameCellBound
    {w levels power k s B : ℕ} (σ : List Op) (space : ℝ)
    (image : (ℕ → BitVec w) → Image w)
    (hspace : ((B + 129 + FixedScaleDispatch.overhead : ℕ) : ℝ) ≤ space) :
    DispatchSupport levels power k s σ space
      (fun η => WithFrameCellBound B (image η)) := by
  intro η i o v _hidx hinv
  apply DispatchBound.leReal_mono
    (y := ((B + 129 + FixedScaleDispatch.overhead : ℕ) : ℕ∞))
  · exact add_le_add (usedCells_le_of_frameCellBound hinv.2.2.2.2) (le_refl _)
  · exact ⟨B + 129 + FixedScaleDispatch.overhead, rfl, hspace⟩

/-- Initialization writes only the header and pass rows in the frame region. -/
def initialFrameCap (b s : ℕ) : ℕ :=
  13 + 5 * FixedScaleController.levels b s

theorem initialized_frameCellBound {w b power k s : ℕ} (z : Config w)
    (hinit : FixedScaleController.Initialized b power k s
      (FixedScaleController.observe (initConfig w [k, s]))
      (FixedScaleController.observe z)) :
    FrameCellBound (initialFrameCap b s) z.mem := by
  let S : Finset ℕ := Finset.Ico header (header + 13) ∪
    Finset.Ico directory (directory + 5 * FixedScaleController.levels b s)
  have hsub : {a | a ∈ frameRegion ∧ z.mem a ≠ 0} ⊆ (S : Set ℕ) := by
    intro a ha
    rcases ha with ⟨⟨ha128, _hacounter⟩, hazero⟩
    by_contra haS
    have houtside : RangeTree.RAM.Outside 64 a := Or.inr ha128
    have h15 : 15 ≤ a := by omega
    have hh : a < header ∨ header + 13 ≤ a := by
      by_cases hlt : a < header
      · exact Or.inl hlt
      · right
        have hge : header ≤ a := Nat.le_of_not_gt hlt
        by_contra hn
        have hlt13 : a < header + 13 := Nat.lt_of_not_ge hn
        exact haS (by simp [S, hge, hlt13])
    have hd : a < directory ∨
        directory + 5 * FixedScaleController.levels b s ≤ a := by
      by_cases hlt : a < directory
      · exact Or.inl hlt
      · right
        have hge : directory ≤ a := Nat.le_of_not_gt hlt
        by_contra hn
        have hltrows : a < directory + 5 * FixedScaleController.levels b s :=
          Nat.lt_of_not_ge hn
        exact haS (by simp [S, hge, hltrows])
    have heq := hinit.2.2.2.2 a houtside h15 hh hd
    have hzNat : (z.mem a).toNat = 0 := by
      calc
        (z.mem a).toNat = (FixedScaleController.observe z).mem a := rfl
        _ = (FixedScaleController.observe (initConfig w [k, s])).mem a := heq
        _ = 0 := rfl
    apply hazero
    apply BitVec.toNat_injective
    simpa using hzNat
  have hcard : S.card ≤ initialFrameCap b s := by
    calc
      S.card ≤ (Finset.Ico header (header + 13)).card +
          (Finset.Ico directory
            (directory + 5 * FixedScaleController.levels b s)).card :=
        Finset.card_union_le _ _
      _ = initialFrameCap b s := by simp [initialFrameCap]
  unfold FrameCellBound cellsIn
  calc
    {a | a ∈ frameRegion ∧ z.mem a ≠ 0}.encard ≤ (S : Set ℕ).encard :=
      Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ ((initialFrameCap b s : ℕ) : ℕ∞) := by exact_mod_cast hcard

/-- Adding the cell bound preserves any zero-memory witness, including at a
nonempty text. -/
theorem withFrameCellBound_nonempty {w : ℕ} {B : ℕ} {image : Image w}
    {es : List Op} {ts : List ℕ} {coins : ℕ}
    (hzero : image es ts coins (fun _ => 0)) :
    WithFrameCellBound B image es ts coins (fun _ => 0) := by
  refine ⟨hzero, ?_⟩
  simp [FrameCellBound, cellsIn]

def initialDispatchCap (b s : ℕ) : ℕ :=
  initialFrameCap b s + 129 + FixedScaleDispatch.overhead

theorem initialized_dispatchBound {w b power k s : ℕ} {z : Config w}
    (hinit : FixedScaleController.Initialized b power k s
      (FixedScaleController.observe (initConfig w [k, s]))
      (FixedScaleController.observe z)) :
    usedCells z + (FixedScaleDispatch.overhead : ℕ∞) ≤
      ((initialDispatchCap b s : ℕ) : ℕ∞) := by
  calc
    usedCells z + (FixedScaleDispatch.overhead : ℕ∞) ≤
        ((initialFrameCap b s + 129 : ℕ) : ℕ∞) +
          (FixedScaleDispatch.overhead : ℕ∞) :=
      add_le_add (usedCells_le_of_frameCellBound (initialized_frameCellBound z hinit))
        (le_refl _)
    _ = ((initialDispatchCap b s : ℕ) : ℕ∞) := by
      simp only [initialDispatchCap, Nat.cast_add]


/-- Exact logarithmic form of the initialization bound. -/
theorem initialFrameCap_formula (b s : ℕ) :
    initialFrameCap b s = 13 + 30 * (b + 16) * Nat.clog 2 s := by
  unfold initialFrameCap FixedScaleController.levels FixedScaleController.rounds
  ring

/-- A linear-in-`s` overestimate; no sequence-length/growth product occurs. -/
theorem initialDispatchCap_le_linear (b s : ℕ) :
    initialDispatchCap b s ≤
      142 + FixedScaleDispatch.overhead + 30 * (b + 16) * s := by
  unfold initialDispatchCap
  rw [initialFrameCap_formula]
  have hc := Nat.mul_le_mul_left (30 * (b + 16))
    (NativeGoodHandlerCoreGlue.clog_two_le_self s)
  omega

/-- The initial cell bound fits the actual fixed-scale allowance for any
sufficiently large `K`.  The required lower bound is completely explicit. -/
theorem initialDispatchCap_le_space_of_largeK
    {levels k s : ℕ} {σ : List Op} {K : ℝ} (hk : 1 ≤ k)
    (hσ : RestrictedSeq k s σ)
    (hK : ((142 + FixedScaleDispatch.overhead + 30 * (levels + 16) : ℕ) : ℝ) ≤ K) :
    ((initialDispatchCap levels s : ℕ) : ℝ) ≤
      K * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ exponent := by
  simp only [exponent, pow_zero, mul_one]
  have htwopow : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hs1 : 1 ≤ s := by
    have hs := hσ.2.1
    omega
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hF : (1 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) := one_le_factor hσ
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hcap := initialDispatchCap_le_linear levels s
  have hcapR : ((initialDispatchCap levels s : ℕ) : ℝ) ≤
      (142 : ℝ) + (FixedScaleDispatch.overhead : ℝ) +
        ((30 * (levels + 16) : ℕ) : ℝ) * (s : ℝ) := by
    exact_mod_cast hcap
  have hconstant : (142 : ℝ) + (FixedScaleDispatch.overhead : ℝ) ≤
      ((142 : ℝ) + (FixedScaleDispatch.overhead : ℝ)) * (s : ℝ) :=
    le_mul_of_one_le_right (by positivity) hsR
  have hKs : (((142 + FixedScaleDispatch.overhead + 30 * (levels + 16) : ℕ) : ℝ)) *
      (s : ℝ) ≤ K * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have hFmul : K * (s : ℝ) ≤ K * (s : ℝ) *
      ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hF
      (mul_nonneg hK0 (show 0 ≤ (s : ℝ) by positivity))
    simpa using h
  calc
    ((initialDispatchCap levels s : ℕ) : ℝ) ≤
        (142 : ℝ) + (FixedScaleDispatch.overhead : ℝ) +
          ((30 * (levels + 16) : ℕ) : ℝ) * (s : ℝ) := hcapR
    _ ≤ (((142 + FixedScaleDispatch.overhead + 30 * (levels + 16) : ℕ) : ℝ)) *
          (s : ℝ) := by
      push_cast
      nlinarith
    _ ≤ K * (s : ℝ) := hKs
    _ ≤ K * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) := hFmul

/-- Kernel-reduced value of dispatch overhead. -/
theorem overhead_eq_640 : FixedScaleDispatch.overhead = 640 := by
  simp [FixedScaleDispatch.overhead, FixedScaleDispatch.decode,
    FixedScaleDispatch.afterTag, FixedScaleDispatch.editInput,
    FixedScaleDispatch.increment, RangeTree.RAM.Cmd.emit,
    RangeTree.RAM.testCode, RangeTree.RAM.Expr.emit,
    RangeTree.RAM.Op.emit, RangeTree.RAM.constCode,
    RangeTree.RAM.Block.size, FixedScaleController.header]

/-- The minimal layout parameter already fits the exact K used by the live
assembly, for every restricted sequence. -/
theorem initialDispatchCap_zero_le_recommendedK_space
    {k s : ℕ} {σ : List Op} (C₀ : ℕ) (hk : 1 ≤ k)
    (hσ : RestrictedSeq k s σ) :
    ((initialDispatchCap 0 s : ℕ) : ℝ) ≤
      recommendedK C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ exponent := by
  simp only [exponent, pow_zero, mul_one]
  have htwopowNat : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hs2 : 2 ≤ s := by
    have hs := hσ.2.1
    omega
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hK := recommendedK_ge_overhead C₀
  rw [overhead_eq_640] at hK
  have hK644 : (644 : ℝ) ≤ recommendedK C₀ := by norm_num at hK ⊢; exact hK
  have hK0 : 0 ≤ recommendedK C₀ := by positivity
  have hKs : (644 : ℝ) * (s : ℝ) ≤ recommendedK C₀ * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hK644 (by positivity)
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ k := by gcongr; norm_num
  have hF : (2 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) := hpow.trans (two_pow_le_factor hσ)
  have hcap := initialDispatchCap_le_linear 0 s
  rw [overhead_eq_640] at hcap
  have hcapR : ((initialDispatchCap 0 s : ℕ) : ℝ) ≤
      (782 : ℝ) + 480 * (s : ℝ) := by
    norm_num at hcap
    exact_mod_cast hcap
  calc
    ((initialDispatchCap 0 s : ℕ) : ℝ) ≤ (782 : ℝ) + 480 * (s : ℝ) := hcapR
    _ ≤ recommendedK C₀ * (s : ℝ) * 2 := by nlinarith
    _ ≤ recommendedK C₀ * (s : ℝ) *
        ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) :=
      mul_le_mul_of_nonneg_left hF (mul_nonneg hK0 (by positivity))

/-- Complete dispatch for any semantic image carrying the initialized global
cell cap at the minimal layout level. -/
theorem dispatchSupport_zeroLevels_of_frameCellBound
    {w power k s : ℕ} {σ : List Op} (C₀ : ℕ)
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (image : (ℕ → BitVec w) → Image w) :
    DispatchSupport 0 power k s σ
      (recommendedK C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ exponent)
      (fun η => WithFrameCellBound (initialFrameCap 0 s) (image η)) := by
  apply dispatchSupport_of_withFrameCellBound σ _ image
  simpa only [initialDispatchCap] using
    initialDispatchCap_zero_le_recommendedK_space C₀ hk hσ

#print axioms DynApproxIdx.Main.Wave6Cells.overhead_eq_640
#print axioms DynApproxIdx.Main.Wave6Cells.initialDispatchCap_zero_le_recommendedK_space
#print axioms DynApproxIdx.Main.Wave6Cells.dispatchSupport_zeroLevels_of_frameCellBound

#print axioms DynApproxIdx.Main.Wave6Cells.frameCellBound_stable
#print axioms DynApproxIdx.Main.Wave6Cells.withFrameCellBound_stable
#print axioms DynApproxIdx.Main.Wave6Cells.encard_le_of_frameCellBound
#print axioms DynApproxIdx.Main.Wave6Cells.dispatchSupport_of_withFrameCellBound
#print axioms DynApproxIdx.Main.Wave6Cells.initialized_frameCellBound
#print axioms DynApproxIdx.Main.Wave6Cells.withFrameCellBound_nonempty
#print axioms DynApproxIdx.Main.Wave6Cells.initialDispatchCap_le_space_of_largeK

end DynApproxIdx.Main.Wave6Cells
end Flattened3
/- END UsedCellsBound -/

/- BEGIN ParseCellAccounting: .ultramath/smxm764bf/m1/ParseCellAccounting.lean -/
section Flattened4

namespace DynApproxIdx.Main.CountingAudit

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeNumericBatch

/-- These are the exact allocation inequalities exported by one good parse
layer. They are additional to the raw rejected edit's `growth U M`. -/
theorem emitted_allocation_bounds {bits : ℕ}
    (p : Plan) (b : NativeFinishEditPatch.RelayData) (wo wn root : ℕ)
    (s d : DynBrooks.Config bits)
    (h : Emitted p b wo wn root s d) :
    wo ≤ wordCharge (DynApproxIdx.Main.OrderedNameTable.count p.dictionary +
      p.left.size p.edges) * p.left.size p.edges ∧
    wn ≤ wordCharge (DynApproxIdx.Main.OrderedNameTable.count p.middleTable +
      p.right.size p.edges) * p.right.size p.edges := by
  exact ⟨h.1, h.2.1⟩

theorem wordCharge_value (N : ℕ) :
    wordCharge N = 1120 * (Nat.log 2 (N + 2) + 1) ^ 2 := by
  rfl

theorem relay_charge_value (H : ℕ) :
    NativeRelayCommitPatch.charge H = 2220 * (3 * H + 4) ^ 3 := by
  rfl

/-- At the proposed level-zero controller, hierarchy height is linear in the
ceiling binary logarithm of the scale. -/
theorem controller_levels_at_zero (s : ℕ) :
    FixedScaleController.levels 0 s = 96 * Nat.clog 2 s := by
  simp only [FixedScaleController.levels, FixedScaleController.rounds]
  ring

/-- The named per-layer relay allowance across `H` layers, before counting
any dictionary interning allocation or the raw fallback edit. -/
def hierarchyRelayAllowance (H : ℕ) : ℕ := H * NativeRelayCommitPatch.charge H

theorem hierarchyRelayAllowance_value (H : ℕ) :
    hierarchyRelayAllowance H = H * (2220 * (3 * H + 4) ^ 3) := by
  rfl

end DynApproxIdx.Main.CountingAudit

#print axioms DynApproxIdx.Main.CountingAudit.emitted_allocation_bounds
#print axioms DynApproxIdx.Main.CountingAudit.controller_levels_at_zero
#print sorries DynApproxIdx.Main.CountingAudit.emitted_allocation_bounds
#print sorries DynApproxIdx.Main.CountingAudit.controller_levels_at_zero
#print sorries DynApproxIdx.Main.CountingAudit.hierarchyRelayAllowance_value
end Flattened4
/- END ParseCellAccounting -/

/- BEGIN CountingImage16: .ultramath/smxm764bf/m7/CountingImage16.lean -/
section Flattened5

/-!
BRIEF16 image: separate arena-room `A` from per-edit cell growth `E`.
All platform facts are imported from their Proved Theorems modules.
-/

namespace DynApproxIdx.Main




end DynApproxIdx.Main

namespace DynApproxIdx.Main.Wave12Counting

open DynBrooks
open RangeTree.RAM
open SignatureArena
open OrderedNameTable
open FixedScaleController (header arenaSize levels directory firstSource PassRow)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackImage (windows growth editCost queryCost)
open NativeFallbackLedger (counted)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (alternatingOps initAlphabet)

/-- The raw good ledger. `A` pays only arena allocation still to come;
`E` pays only the (possibly much larger) nonzero-cell growth. -/
lemma top_le_inv_of_room {U inv top N n A : ℕ}
    (hscale : NativeEnterRejectedMode.descriptor U + 6 ≤ inv)
    (hroom : top + (N - n) * A ≤ NativeEnterRejectedMode.width U) : top ≤ inv := by
  have htop : top ≤ NativeEnterRejectedMode.width U :=
    (Nat.le_add_right top ((N - n) * A)).trans hroom
  simp only [NativeEnterRejectedMode.descriptor,
    NativeEnterRejectedMode.width] at hscale htop ⊢
  omega

/-- Transport a split ledger across the fixed-scale frame. -/
theorem goodLedger_stable {w sc M X E A N n : ℕ} {T : List ℕ}
    {a b : ℕ → BitVec w} (h : GoodLedger sc M X E A N n T a)
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    GoodLedger sc M X E A N n T b := by
  rcases h with ⟨U, inv, B, top, t, L, old, hLive, hn, hL, hroom, hB, hM,
    htop, hcells, hgrowth⟩
  have htopInv := top_le_inv_of_room hLive.scale.2.1 htop
  have hLive' : NativeRejectedLive.Live (cap sc) U inv B top t L old T
      ⟨fun j => (b j).toNat, [], []⟩ := by
    apply native_rejected_live_frame (cap sc) U inv B top t L old T
      ⟨fun j => (a j).toNat, [], []⟩ ⟨fun j => (b j).toNat, [], []⟩ hLive htopInv
    intro j hj _ hjc
    exact congrArg BitVec.toNat (hframe j hj hjc)
  have hceq : cellsIn b (counted U inv M) = cellsIn a (counted U inv M) := by
    apply native_count_cells_by_frame.2.2.1
    intro j hj
    exact hframe j hj.1 hj.2.1
  exact ⟨U, inv, B, top, t, L, old, hLive', hn, hL, hroom, hB, hM, htop,
    hceq ▸ hcells, hgrowth⟩

/-- Cost-free good fallback image with split cell/room allowances. -/
theorem goodImage_of_combined_empty {w sc M X E E₀ A N C D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : NativeGoodCombinedTextImage.Image w sc M X E₀ N C D H U dictScale B
      ops arenas es ts coins m) (hes : es = []) :
    goodImage w sc M X E A N D H U dictScale B ops arenas es ts coins m := by
  subst es
  refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2.1, ?_⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  intro hn
  exact (hn rfl).elim

/-- Transport the unchanged no-letter parse witness. Its two frame domains
follow from `Image.directory` and `Arena.Enough`, respectively. -/
theorem noLetter_stable {ops : ℕ → FragmentPass}
    {arenas : Pass → NativeMeasuredSplice.Arena} {D H top U : ℕ}
    {rows : ℕ → PassRow} {xs : ℕ → Table} {dones : Pass → Finset ℕ}
    {decs : ℕ → ℕ → ParseSymbol} {names : ℕ → ParseSymbol → ℕ} {w : ℕ}
    (hU : header + 2 < U) {a b : ℕ → BitVec w}
    (h : ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state a))
    (hready : ∀ mo, highReady (minSource D H) (dones mo))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state b) := by
  apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names
    (state a) (state b) h hready
  · intro c hDc _hct
    have hD : 160 ≤ D := h.1.1.directory
    have hge : 128 ≤ c := by omega
    have hne : c ≠ header + 2 := by
      norm_num [header]
      omega
    exact congrArg BitVec.toNat (hframe c hge hne)
  · intro l hl q hq k hk
    have hav := h.1.1.levels l hl
    have ha : NativeMeasuredSplice.Enough (NativeParseLevels.arenaAt ops arenas l) := hav.1
    have hlim : (NativeParseLevels.arenaAt ops arenas l).limit = U := hav.2.2.1
    have hClim : (NativeParseLevels.arenaAt ops arenas l).limit ≤
        (NativeParseLevels.arenaAt ops arenas l).C := ha.2.2.1
    have h128 : 128 ≤ (NativeParseLevels.arenaAt ops arenas l).limit := ha.2.1
    have haddr : 128 ≤ MeasuredSpliceCompanion.base
        (NativeParseLevels.arenaAt ops arenas l).C q + k := by
      have hq' : q < (NativeParseLevels.arenaAt ops arenas l).limit := hq
      simp only [MeasuredSpliceCompanion.base]
      omega
    have hne : MeasuredSpliceCompanion.base (NativeParseLevels.arenaAt ops arenas l).C q + k ≠
        header + 2 := by
      simp only [MeasuredSpliceCompanion.base]
      norm_num [header] at hU ⊢
      omega
    exact congrArg BitVec.toNat (hframe _ haddr hne)

/-- Global-dictionary transport uses the proved reachable-record frame and
its explicit `160 ≤ p` floor. -/
theorem globalHolds_stable {dictScale B top w : ℕ} {a b : ℕ → BitVec w}
    (h : NativeGoodGlobalDictionaryImage.Holds dictScale B top (state a))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    NativeGoodGlobalDictionaryImage.Holds dictScale B top (state b) := by
  rcases h with ⟨htop, hhead, dictionary, vocabulary, hplaced, hmodel, hfloor⟩
  have hhead' : (b (header + 8)).toNat = top := by
    rw [hframe (header + 8) (by norm_num [header]) (by norm_num [header])]
    exact hhead
  have hqr : (b (header + 9)).toNat = (a (header + 9)).toNat := by
    exact congrArg BitVec.toNat
      (hframe (header + 9) (by norm_num [header]) (by norm_num [header]))
  obtain ⟨hplaced', hoptional⟩ := native_transport_signature_reachable_records.2.2
    B (cap dictScale) top B top (header + 9) (header + 9)
    (state a) (state b) dictionary hplaced le_rfl le_rfl hqr (by
      intro p hp j hj
      have hp160 := hfloor p hp
      have hge : 128 ≤ p + j := by omega
      have hne : p + j ≠ header + 2 := by
        norm_num [header]
        omega
      exact congrArg BitVec.toNat (hframe (p + j) hge hne))
  refine ⟨htop, hhead', dictionary, vocabulary, hplaced', hmodel, ?_⟩
  intro i hi
  rw [hoptional] at hi
  exact hfloor i hi

/-- Fallback-image stability now follows directly from the split ledger. -/
theorem fallbackImage_stable {w : ℕ} (sc M X E A N : ℕ) :
    Stable (fallbackImage (w := w) sc M X E A N) := by
  intro es ts coins a b h hframe
  have flag_ge : 128 ≤ flagCell := by decide
  have flag_ne : flagCell ≠ header + 2 := by decide
  refine ⟨?_, h.2.1, ?_⟩
  · have hm := congrArg BitVec.toNat (hframe flagCell flag_ge flag_ne)
    exact hm.trans h.1
  · intro hes
    apply goodLedger_stable (h.2.2 hes)
    intro j hj hjc
    by_cases hjf : j = flagCell
    · subst j
      simp
    · simp only [Function.update_of_ne hjf]
      exact hframe j hj hjc

/-- Stability of the combined split-ledger image. -/
theorem goodImage_stable (w sc M X E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (goodImage w sc M X E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  have hf := fallbackImage_stable sc M X E A N es ts coins a b h.1.1.1 hframe
  rcases h.1.1.2 with ⟨top, rows, xs, dones, decs, names, hp, hr⟩
  have hp' := noLetter_stable hU hp hr hframe
  rcases h.1.2 with ⟨top', rows', xs', dones', decs', names', hp0, hr0, htext⟩
  have hp0' := noLetter_stable hU hp0 hr0 hframe
  rcases h.2 with ⟨gTop, hg⟩
  exact ⟨⟨⟨hf, top, rows, xs, dones, decs, names, hp', hr⟩,
    top', rows', xs', dones', decs', names', hp0', hr0, htext⟩,
    gTop, globalHolds_stable hg hframe⟩

/-- The semantic image plus the only empty-history occupancy obligation. -/
theorem countingImage_stable (w sc M X I E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (countingImage w sc M X I E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  refine ⟨goodImage_stable w sc M X E A N D H U dictScale B hU ops arenas
    es ts coins a b h.1 hframe, ?_⟩
  intro hes
  exact Wave6Cells.frameCellBound_stable I es ts coins a b (h.2 hes) hframe

theorem countingImage_goodLedger {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : countingImage w sc M X I E A N D H U dictScale B ops arenas es ts coins m)
    (hes : es ≠ []) :
    GoodLedger sc M X E A N es.length ts (Function.update m flagCell 1) :=
  h.1.1.1.1.2.2 hes

theorem countingImage_flag {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : countingImage w sc M X I E A N D H U dictScale B ops arenas es ts coins m) :
    (m flagCell).toNat = 0 := h.1.1.1.1.1

/-- Counted cells plus the controller cells and the two windows/workspace. -/
theorem nonzeroCells_le_of_counted {w U inv M bound : ℕ} {m : ℕ → BitVec w}
    (hcells : cellsIn m (counted U inv M) ≤ (bound : ℕ∞)) :
    {a | m a ≠ 0}.encard ≤ ((bound + (2 * M + 137) : ℕ) : ℕ∞) := by
  let S : Finset ℕ := (Finset.range 128 ∪ {header + 2}) ∪ windows U inv M
  have hcompl : (counted U inv M)ᶜ = (S : Set ℕ) := DispatchBound.counted_compl U inv M
  have hScard : S.card ≤ 2 * M + 137 := by
    calc
      S.card ≤ (Finset.range 128 ∪ {header + 2}).card + (windows U inv M).card :=
        Finset.card_union_le _ _
      _ ≤ ((Finset.range 128).card + ({header + 2} : Finset ℕ).card) +
          (windows U inv M).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (128 + 1) + (2 * M + 8) := by
        have hw := DispatchBound.windows_card_le U inv M
        simp only [Finset.card_range, Finset.card_singleton]
        omega
      _ = 2 * M + 137 := by omega
  have hsplit : {a | m a ≠ 0}.encard =
      cellsIn m (counted U inv M) + cellsIn m (counted U inv M)ᶜ :=
    native_count_cells_by_frame.2.1 w m (counted U inv M)
  have houtside : cellsIn m (counted U inv M)ᶜ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by
    calc
      cellsIn m (counted U inv M)ᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) := native_count_cells_by_frame.2.2.2 w m S
      _ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by exact_mod_cast hScard
  rw [hsplit]
  exact (add_le_add hcells houtside).trans_eq (Nat.cast_add _ _).symm

theorem nonzeroCells_le_of_goodLedger {w sc M X E A N n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} (h : GoodLedger sc M X E A N n T m) :
    {a | m a ≠ 0}.encard ≤ ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  rcases h with ⟨U, inv, B, top, t, L, old, hLive, hn, hL, hroom, hB, hM,
    htop, hcells, hgrowth⟩
  exact nonzeroCells_le_of_counted hcells

/-- Occupancy at both empty and nonempty histories. -/
theorem countingImage_usedCells_le {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {v : Config w}
    (h : countingImage w sc M X I E A N D H U dictScale B ops arenas es ts coins v.mem) :
    usedCells v ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  by_cases hes : es = []
  · have hc := Wave6Cells.usedCells_le_of_frameCellBound (h.2 hes)
    calc
      usedCells v ≤ ((I + 129 : ℕ) : ℕ∞) := hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show I + 129 ≤ I + X + es.length * E + (2 * M + 137) by
          simp only [hes, List.length_nil, Nat.zero_mul, Nat.add_zero]
          omega)
  · have hflag : v.mem flagCell = 0 := by
      apply BitVec.toNat_injective
      simpa using countingImage_flag h
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := nonzeroCells_le_of_goodLedger (countingImage_goodLedger h hes)
    calc
      usedCells v ≤ ((X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := hu.trans hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show X + es.length * E + (2 * M + 137) ≤
          I + X + es.length * E + (2 * M + 137) by omega)

theorem uniformImage_initialized (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized nlevels power k scale
        (FixedScaleController.observe (initConfig w [k, scale]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → uniformImage w sc M E A N nlevels power scale ops η [] [] 0 z.mem := by
  intro η z hinit hcoin
  dsimp only [uniformImage]
  let U := arenaSize nlevels power scale
  let H := levels nlevels scale
  let A0 := initAlphabet sc U H
  have hU : 128 ≤ U := NativeGoodHandlerCoreGlue.oneHundredTwentyEight_le_arenaSize
    nlevels power scale
  have hsource : firstSource nlevels scale ≤ U :=
    NativeGoodHandlerCoreGlue.firstSource_le_arenaSize nlevels power scale
  have hsourceFloor : 160 ≤ firstSource nlevels scale := by
    unfold firstSource directory levels FixedScaleController.rounds
    omega
  have hA : A0 < cap A0 := NativeGoodHandlerCoreGlue.lt_cap_self A0
  have hB : U < cap A0 := by
    apply lt_of_le_of_lt _ hA
    dsimp [A0, initAlphabet]
    omega
  have hjobs : 66 * U + 32 ≤ 67 * U := by omega
  have hjobsCap : 67 * U + U + 1 < cap A0 := by
    apply lt_of_le_of_lt _ hA
    dsimp [A0, initAlphabet]
    omega
  have hHCap : H + 1 < cap A0 := by
    apply lt_of_le_of_lt _ hA
    dsimp [A0, initAlphabet]
    omega
  have hlayoutCap : (71 + H) * U < cap A0 := by
    apply lt_of_le_of_lt _ hA
    dsimp [A0, initAlphabet]
    omega
  have hzero : ∀ i, (FixedScaleController.observe (initConfig w [k, scale])).mem i = 0 := by
    intro i
    rfl
  have himage := native_good_combined_text_image.2 w sc M 0 A N 0 nlevels power k scale
    (cap A0) U (67 * U) A0 ops z hinit hzero hkind hB hU hjobs
    hjobsCap hHCap hsource hsourceFloor hlayoutCap hcoin rfl
  refine ⟨goodImage_of_combined_empty himage rfl, ?_⟩
  intro _hes
  exact Wave6Cells.initialized_frameCellBound z hinit

lemma power_arena_floor (nlevels power scale : ℕ) :
    256 ≤ arenaSize nlevels power scale := by
  have hp : 1 ≤ (scale + 3) ^ power := by
    simpa using Nat.one_le_pow' power (scale + 2)
  calc
    256 ≤ 256 + 60 * (nlevels + 16) * scale := by omega
    _ = (256 + 60 * (nlevels + 16) * scale) * 1 := by simp
    _ ≤ (256 + 60 * (nlevels + 16) * scale) * (scale + 3) ^ power :=
      Nat.mul_le_mul_left _ hp
    _ = arenaSize nlevels power scale := rfl

/-- Standard-layout persistent-image package for any legal parse schedule. -/
theorem persistent_internal (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    PersistentImage nlevels power k scale w
      (uniformImage w sc M E A N nlevels power scale ops) := by
  refine ⟨?_, uniformImage_initialized w sc M E A N nlevels power k scale ops hkind⟩
  intro η
  apply countingImage_stable
  have h := power_arena_floor nlevels power scale
  norm_num [header] at h ⊢
  omega

/-- Full dispatch bound, including the operation overhead. -/
theorem dispatchSupport_uniformImage {w k levels power s : ℕ} (σ : List Op) (space : ℝ)
    (ops : ℕ → FragmentPass) (sc M E A N : ℕ)
    (hN : ∀ i, (editHistory σ i).length ≤ N)
    (hspace : ((initialCells levels s + N * E + 2 * M + 777 : ℕ) : ℝ) ≤ space) :
    DispatchSupport levels power k s σ space
      (uniformImage w sc M E A N levels power s ops) := by
  intro η i o v _hidx hinv
  have hc := countingImage_usedCells_le hinv.2.2.2
  have hn := Nat.mul_le_mul_right E (hN i)
  have hnat : initialCells levels s + 0 + (editHistory σ i).length * E + (2 * M + 137) +
      overhead ≤ initialCells levels s + N * E + 2 * M + 777 := by
    rw [Wave6Cells.overhead_eq_640]
    omega
  apply DispatchBound.leReal_mono
    (y := ((initialCells levels s + N * E + 2 * M + 777 : ℕ) : ℕ∞))
  · calc
      usedCells v + (overhead : ℕ∞) ≤
          ((initialCells levels s + 0 + (editHistory σ i).length * E +
            (2 * M + 137) : ℕ) : ℕ∞) + (overhead : ℕ∞) := add_le_add hc (le_refl _)
      _ = ((initialCells levels s + 0 + (editHistory σ i).length * E +
          (2 * M + 137) + overhead : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ ≤ ((initialCells levels s + N * E + 2 * M + 777 : ℕ) : ℕ∞) := by
        exact_mod_cast hnat
  · exact ⟨initialCells levels s + N * E + 2 * M + 777, rfl, hspace⟩

/-- Parameters fixed by BRIEF16. -/
def scaleBound (k s : ℕ) (σ : List Op) : ℕ := s + maxLen k σ + maxWord σ
def windowBound (k : ℕ) (σ : List Op) : ℕ := maxLen k σ + k + 1
def roomBudget (k : ℕ) (σ : List Op) : ℕ :=
  1100 * (NativeFallbackImage.spliceBound (windowBound k σ)) ^ 2 + 8 * windowBound k σ + 64
def growthBudget (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  max (growth (arenaSize nlevels power s) (windowBound k σ))
    (CountingAudit.hierarchyRelayAllowance (levels nlevels s))
def allocation (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  initialCells nlevels s + σ.length * growthBudget nlevels power k s σ + 2 * windowBound k σ + 777

/-- Static one-scale residual, before closing arithmetic. -/
def ScaleResidual (K : ℝ) (C₀ : ℕ) {w : ℕ} (k s : ℕ) (σ : List Op)
    (ops : ℕ → FragmentPass) (updates queries : ℕ → Program) : Prop :=
  ScaleArithmetic 2 3 C₀ K k s ∧
  ((allocation 0 1 k s σ : ℕ) : ℝ) ≤
    K * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
      (Real.logb 2 s) ^ 3 ∧
  EditSupport 2 3 0 1 updates queries K k s σ Set.univ
    (uniformImage w (scaleBound k s σ) (windowBound k σ)
      (growthBudget 0 1 k s σ) (roomBudget k σ) σ.length 0 1 s ops) ∧
  QuerySupport 2 3 0 1 updates queries K k s σ Set.univ
    (uniformImage w (scaleBound k s σ) (windowBound k σ)
      (growthBudget 0 1 k s σ) (roomBudget k σ) σ.length 0 1 s ops)

/-- Static scale assembly for any legal schedule. -/
theorem scaleSupport_of_scaleResidual {K : ℝ} {C₀ w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass} {updates queries : ℕ → Program} (b : ℝ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs)
    (h : ScaleResidual K C₀ k s σ ops updates queries (w := w)) :
    ScaleSupport (w := w) 2 3 b 0 1 updates queries K k s σ := by
  refine ⟨Set.univ,
    uniformImage w (scaleBound k s σ) (windowBound k σ)
      (growthBudget 0 1 k s σ) (roomBudget k σ) σ.length 0 1 s ops,
    by simp [GoodEvent],
    persistent_internal w (scaleBound k s σ) (windowBound k σ)
      (growthBudget 0 1 k s σ) (roomBudget k σ) σ.length 0 1 k s ops hkind, ?_, h.2.2.1, h.2.2.2⟩
  exact dispatchSupport_uniformImage σ _ ops (scaleBound k s σ) (windowBound k σ)
    (growthBudget 0 1 k s σ) (roomBudget k σ) σ.length
    (fun i => DispatchBound.editHistory_length_le σ i) h.2.1

/-- Programs, schedule, and residual required for realization. -/
def RealizesResidual (b : ℝ) (d₀ C₀ : ℕ) : Prop :=
  ∃ (ops : ℕ → FragmentPass) (updates queries : ℕ → Program) (K : ℝ),
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) ∧
    0 < K ∧ (C₀ : ℝ) ≤ K ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
      ∀ w : ℕ, recommendedD d₀ * Nat.clog 2
        (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ScaleResidual K C₀ k s σ ops updates queries (w := w)

/-- Reduced realization at exponent three, levels zero and power one. -/
theorem realizes_of_realizesResidual (b : ℝ) (d₀ C₀ : ℕ)
    (h : RealizesResidual b d₀ C₀) :
    ∃ (updates queries : ℕ → Program) (K : ℝ),
      NativeFixedScaleHandlers.Realizes 2 3 b 0 1 d₀ C₀ updates queries K
        (recommendedD d₀) := by
  rcases h with ⟨ops, updates, queries, K, hkind, hK, hCK, hres⟩
  refine ⟨updates, queries, K, ?_⟩
  apply realizes_of_scaleSupport 2 3 b 0 1 d₀ C₀ updates queries K
    (recommendedD d₀) hK (le_max_left _ _) (le_max_right _ _) hCK
  · intro k hk s σ hσ
    exact (hres k hk s σ hσ
      (recommendedD d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3)) le_rfl).1
  · intro k hk s σ hσ w hw
    exact scaleSupport_of_scaleResidual b hkind (hres k hk s σ hσ w hw)

end DynApproxIdx.Main.Wave12Counting

#print axioms DynApproxIdx.Main.Wave12Counting.goodLedger_stable
#print sorries DynApproxIdx.Main.Wave12Counting.goodLedger_stable
#print axioms DynApproxIdx.Main.Wave12Counting.goodImage_stable
#print sorries DynApproxIdx.Main.Wave12Counting.goodImage_stable
#print axioms DynApproxIdx.Main.Wave12Counting.persistent_internal
#print sorries DynApproxIdx.Main.Wave12Counting.persistent_internal
#print axioms DynApproxIdx.Main.Wave12Counting.countingImage_usedCells_le
#print sorries DynApproxIdx.Main.Wave12Counting.countingImage_usedCells_le
#print axioms DynApproxIdx.Main.Wave12Counting.dispatchSupport_uniformImage
#print sorries DynApproxIdx.Main.Wave12Counting.dispatchSupport_uniformImage
#print axioms DynApproxIdx.Main.Wave12Counting.scaleSupport_of_scaleResidual
#print sorries DynApproxIdx.Main.Wave12Counting.scaleSupport_of_scaleResidual
end Flattened5
/- END CountingImage16 -/


open DynApproxIdx.Main DynApproxIdx.Main.FixedScaleInterface DynApproxIdx.Main.Wave12Counting in
theorem solution (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    PersistentImage nlevels power k scale w
      (uniformImage w sc M E A N nlevels power scale ops) :=
  DynApproxIdx.Main.Wave12Counting.persistent_internal w sc M E A N nlevels power k scale ops hkind

#print axioms DynApproxIdx.Main.Wave12Counting.persistent_internal
#print sorries DynApproxIdx.Main.Wave12Counting.persistent_internal
#print axioms solution
#print sorries solution
