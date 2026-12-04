-- Prove2me | solution 1 for GlobalTheory.LogU.map_inv_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:26:57.509074+00:00
-- url     : https://prove2.me/submissions/cce420e2-9422-4ac1-9324-3936561e1104

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAddStatement
import Definitions.hex_44.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAcrisLogOneAddAddOfMulStatement
import Definitions.hex_a5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUnitTeichmullerPrincipalUnitSplitStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_88.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTeichmullerLogUnitBcris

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
open GlobalTheory GlobalTheory.LogU
open GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LogU
theorem _root_.solution {R : Type} [CommRing R] (f : R →+* R) (u : Rˣ) (h : f u = u) :
    f (↑u⁻¹ : R) = ↑u⁻¹ := by
  have h1 := congrArg f (Units.inv_mul u)
  rw [map_mul, h, map_one] at h1
  calc f (↑u⁻¹ : R) = f ↑u⁻¹ * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = ↑u⁻¹ := by rw [← mul_assoc, h1, one_mul]
end GlobalTheory.LogU
