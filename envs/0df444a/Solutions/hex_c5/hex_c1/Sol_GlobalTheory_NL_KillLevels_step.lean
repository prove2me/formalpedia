-- Prove2me | solution 1 for GlobalTheory.NL.KillLevels.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:30:00.008735+00:00
-- url     : https://prove2.me/submissions/461d8fcf-3396-420e-90d9-bc5ef8ec9eb3

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_1b.hex_ea.Thm_GlobalTheory_NL_KillLevels_Ex_eq
import Theorems.hex_72.hex_90.Thm_GlobalTheory_NL_KillLevels_SubF_mono
import Theorems.hex_1b.hex_11.Thm_GlobalTheory_NL_KillLevels_Ex_sub_smul
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_22.Thm_GlobalTheory_T_powerSeriesTwistedScaling_triangular_laurent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P} {F : LocFon l P AI H}
  {K : FinExt l} {s : ℕ} {LL : FinExt l}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.NL.KillLevels
theorem _root_.solution (C : LocCmpT l P AI H F) (h : Good K s LL) (T : Lt K LL) (i : Let K) (ζ : ↥LL.1)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (y : ℕ) (w : PowerSeries ↥LL.1)
    (hw0 : PowerSeries.constantCoeff w = algebraMap ↥(OL LL) ↥LL.1
      ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ (-(y : ℤ)))
    (hγN : ∀ z : (H.W K s LL h).DD T, (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T →
      (H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z ∈ (H.W K s LL h).N T)
    (hw : ∀ (z : (H.W K s LL h).DD T) (hz : (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T)
      (hγ : (H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z ∈ (H.W K s LL h).N T) (j : ℤ),
      ex C h T i ζ ⟨(H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z, hγ⟩ j =
        conv w (fun m => algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ m •
          ex C h T i ζ ⟨(H.W K s LL h).Q ^ y • z, hz⟩ m) j)
    (hE : ∀ z : (H.W K s LL h).DD T, (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T →
      ∀ j, Ex C h T i ζ y z j ∈ SubF H h T i τ j)
    (d : ↥(OL LL)) (z : (H.W K s LL h).DD T) (k : ℤ) (hz : (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T)
    (hk : ∀ j < k, Ex C h T i ζ y z j ∈ SubF H h T i τ (j - y)) :
    (∀ j < k, Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) j ∈ SubF H h T i τ (j - y)) ∧
      (algebraMap ↥(OL LL) ↥LL.1 d =
          algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ (k - y) →
        Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) k ∈ SubF H h T i τ (k - y)) := by
  have hform : ∀ j, Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) j =
      conv w (fun m => algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ m •
        Ex C h T i ζ y z m) j - algebraMap ↥(OL LL) ↥LL.1 d • Ex C h T i ζ y z j := by
    intro j
    rw [Ex_sub_smul C h T i ζ y z d hz (hγN z hz) j, Ex_eq C h T i ζ y _ (hγN z hz),
      Ex_eq C h T i ζ y z hz, hw z hz (hγN z hz) j]
  have hbdd : ∃ m : ℤ, ∀ j < m, Ex C h T i ζ y z j = 0 := by
    obtain ⟨m, hm⟩ := (C.C K s LL h).tie.levB_supp T i ζ ⟨_, hz⟩
    exact ⟨m, fun j hj => by rw [Ex_eq C h T i ζ y z hz]; exact hm j hj⟩
  obtain ⟨-, -, h3, h4⟩ := GlobalTheory.T.powerSeriesTwistedScaling_triangular_laurent w
    (algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)))
    (SubF H h T i τ) (SubF_mono H h T i τ) y (Ex C h T i ζ y z) hbdd (hE z hz) k hk
  refine ⟨fun j hj => ?_, fun hd => ?_⟩
  · rw [hform j]
    exact (SubF H h T i τ _).sub_mem (h3 j hj) ((SubF H h T i τ _).smul_mem _ (hk j hj))
  · rw [hform k, hd]
    have hu0 : algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ≠ 0 :=
      (((H.W K s LL h).χΓ (H.W K s LL h).gam).isUnit.map (algebraMap ↥(OL LL) ↥LL.1)).ne_zero
    have e : algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ (k - (y : ℤ)) =
        PowerSeries.constantCoeff w *
          algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ k := by
      rw [hw0, ← zpow_add₀ hu0, neg_add_eq_sub]
    rw [e]
    exact h4
end GlobalTheory.NL.KillLevels
