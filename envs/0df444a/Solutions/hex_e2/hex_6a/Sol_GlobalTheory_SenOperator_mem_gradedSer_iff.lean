-- Prove2me | solution 1 for GlobalTheory.SenOperator.mem_gradedSer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:53:40.653777+00:00
-- url     : https://prove2.me/submissions/ac3e8570-6e89-4451-9b07-7e073e0bd711

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramifiedStatement
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevelStatement
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
import Theorems.hex_b8.hex_c6.Thm_GlobalTheory_SenLines_SplitFil_exists_coef
import Theorems.hex_27.hex_87.Thm_GlobalTheory_SenLines_SplitFil_gradedSer_eq_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
open GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries
variable {F M M' N : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
namespace GlobalTheory.SenOperator
theorem _root_.solution {r : ℕ} (u : Fin r → ℤ) (d : Fin r → M) (A : ℤ → Submodule F M)
    (hA : ∀ a, A a = Submodule.span F (d '' {k | a ≤ u k})) (y : ℤ → M) :
    y ∈ gradedSer A ↔ IsLaurent y ∧ ∀ k, y k ∈ A (-k) := by
  constructor
  · intro hy
    refine Submodule.iSup_induction _ (motive := fun y => IsLaurent y ∧ ∀ k, y k ∈ A (-k)) hy ?_ ?_ ?_
    · rintro a y ⟨h0, h1⟩
      refine ⟨⟨-a, h0⟩, fun k => ?_⟩
      by_cases hk : k < -a
      · rw [h0 k hk]; exact zero_mem _
      · have := h1 k
        rw [hA] at this ⊢
        exact Submodule.span_mono (Set.image_mono fun s (hs : a ≤ u s) => show -k ≤ u s by omega) this
    · exact ⟨⟨0, fun _ _ => rfl⟩, fun _ => zero_mem _⟩
    · rintro y z ⟨⟨m, hm⟩, hy⟩ ⟨⟨m', hm'⟩, hz⟩
      exact ⟨⟨min m m', fun k hk => by
        rw [Pi.add_apply, hm k (by omega), hm' k (by omega), add_zero]⟩, fun k => add_mem (hy k) (hz k)⟩
  · rintro ⟨-, hy⟩
    rw [SplitFil.gradedSer_eq_range u d A hA]
    have hex : ∀ m : ℤ, ∃ c : Fin r → F, (∀ k, u k < -m → c k = 0) ∧ y m = ∑ k, c k • d k := fun m =>
      SplitFil.exists_coef u d (-m) (y m) (hA _ ▸ hy m)
    choose c hc hyc using hex
    refine ⟨fun k => PowerSeries.mk fun j => c ((j : ℤ) - u k) k, ?_⟩
    funext m
    change (∑ k, serLine (u k) (d k) (PowerSeries.mk fun j => c ((j : ℤ) - u k) k)) m = y m
    rw [Finset.sum_apply, hyc]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold serLine
    split_ifs with h
    · rw [coeff_mk, Int.toNat_of_nonneg h, add_sub_cancel_right]
    · rw [hc m k (by omega), zero_smul]
end GlobalTheory.SenOperator
