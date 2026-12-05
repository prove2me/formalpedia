-- Prove2me | Theorems.hex_13.hex_81.Thm_P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
-- name    : P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:08.975917+00:00
-- url     : https://prove2.me/theorems/1381b4eb-bdd3-53eb-bc37-006661f7bc5d
-- title:
--   P2 M Global Theory Sst Per Cob coef   347228c5c984: P2 M Global Theory Sst Per Cob coef   347228c5c984
-- statement:
--   The P2 M Global Theory Sst Per Cob coef   347228c5c984 construction uses the P2 M Global Theory Sst Per Cob coef   347228c5c984 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableExpCocycleCoboundaryModFil.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableExpCocycleCoboundaryModFil.lean#L113-L122

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SstPer GlobalTheory.SstPer.Cob
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984 (C : Core l) {K : FinExt l} (bk : BK K) {I : Ideal (Per.BdRp l)} (H : bk.S →+* Per.BdRp l ⧸ I)
    (hH : ∀ w, H (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w))) {KK L n : ℕ}
    (hn : ‖ecoefQ l KK L n‖ ≤ 1) :
    H (PowerSeries.C (algebraMap ℤ_[l] (Wq l bk.a) ((-1) ^ n * ecoef l KK L n))) =
      (l : Per.BdRp l ⧸ I) ^ KK * Ideal.Quotient.mk I (qD C ((n.factorial : ℚ)⁻¹)) *
        (-(Ideal.Quotient.mk I (qD C ((l : ℚ)⁻¹)) ^ L)) ^ n := by sorry

alias «GlobalTheory».«SstPer».«Cob».«coef_Λ» := P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
