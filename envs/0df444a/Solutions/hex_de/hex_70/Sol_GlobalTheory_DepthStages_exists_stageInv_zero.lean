-- Prove2me | solution 1 for GlobalTheory.DepthStages.exists_stageInv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:37:42.819247+00:00
-- url     : https://prove2.me/submissions/a975f15f-a2f1-4cc4-a567-f437b888a68b

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_DepthStages_exists_stage
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_DepthStages_odd_val_add_one
import Theorems.hex_70.hex_1e.Thm_GlobalTheory_T_mem_span_tangent_of_type_of_isBasis
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.DepthStages
theorem _root_.solution [IsAlgClosed C] [CharZero C] {p : ℕ} (hp : p.Prime)
    (hv : v (p : C) = 1) {h : ℕ} (h0 : 0 < h) (hh : Even h) {ty : Fin d → ZMod h} {G : LogFGL v d}
    {γ : Fin d → Fin d → PowerSeries C} (hB : IsBasis G p ty γ) {j : ℕ}
    (hj : ∀ i : ZMod h, Odd i.val → (Finset.univ.filter fun a => ty a = i).card ≤ j) :
    ∃ (γ' : Fin d → Fin d → PowerSeries C) (dp : Fin d → ℤ), StageInv G p ty j 0 γ' dp := by
  classical
  obtain ⟨γ', D, hB', hD, -, -, hW⟩ := exists_stage hp hv hB
    (fun i => Finset.univ.filter fun a => ty a = i ∧ Even i.val)
    (fun i a ha => (Finset.mem_filter.1 ha).2.1) (le_refl 1) j (fun _ => ⊥) (by
      intro i
      by_cases hi : Even i.val
      · refine ⟨(Finset.univ.filter fun c => ty c = i + 1).image fun c => Pi.single c (1 : C),
          Finset.card_image_le.trans (hj _ (odd_val_add_one h0 hh hi)), fun a ha => ?_⟩
        have hai : ty a = i := (Finset.mem_filter.1 ha).2.1
        rw [bot_sup_eq, ← Finset.univ_sum_single (G.lc p (γ a) 1)]
        refine Submodule.sum_mem _ fun c _ => ?_
        by_cases hc : ty c = i + 1
        · have e : (Pi.single c (G.lc p (γ a) 1 c) : Fin d → C) =
              G.lc p (γ a) 1 c • (Pi.single c (1 : C) : Fin d → C) := by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [e]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          simp only [Finset.coe_image]
          exact ⟨c, by simpa using hc, rfl⟩
        · rw [(hB.2.1 a).2 1 c (by rw [hai]; simpa using hc), Pi.single_zero]
          exact Submodule.zero_mem _
      · exact ⟨∅, by simp, fun a ha => absurd (Finset.mem_filter.1 ha).2.2 hi⟩)
  refine ⟨γ', fun a => if Even (ty a).val ∧ a ∉ D (ty a) then 0 else -1, hB', fun a => ?_,
    fun a ha => ?_, fun i hi l hl => ?_, fun a ha => ?_⟩
  · dsimp only; split_ifs <;> simp
  · exact if_neg fun hc => (Nat.not_even_iff_odd.2 ha) hc.1
  · refine (Finset.card_le_card fun a ha => ?_).trans (hD i)
    obtain ⟨-, rfl, hal⟩ := Finset.mem_filter.1 ha
    by_contra haD
    dsimp only at hal
    rw [if_pos ⟨hi, haD⟩] at hal
    simp only [Nat.cast_zero] at hl
    omega
  · have hc : Even (ty a).val ∧ a ∉ D (ty a) := by
      by_contra hc
      simp only [if_neg hc] at ha
      omega
    refine ⟨(Submodule.mem_bot C).1 (hW a (by simpa using hc.1) hc.2), ?_⟩
    refine Submodule.span_mono ?_ (GlobalTheory.T.mem_span_tangent_of_type_of_isBasis C v p d h ty G γ' hB' (ty a + 2) _ fun c hc' =>
      (hB'.2.1 a).2 2 c (by simpa using hc'))
    rintro _ ⟨b, rfl⟩
    refine ⟨⟨b.1, b.2, ?_⟩, rfl⟩
    dsimp only
    rw [if_pos hc]
    split_ifs <;> simp
end GlobalTheory.DepthStages
