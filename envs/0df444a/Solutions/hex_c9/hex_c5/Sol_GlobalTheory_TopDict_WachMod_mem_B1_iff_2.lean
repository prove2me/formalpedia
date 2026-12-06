-- Prove2me | solution 2 for GlobalTheory.TopDict.WachMod_mem_B1_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:05.821707+00:00
-- url     : https://prove2.me/submissions/c6d9e6c8-19d4-476d-a321-1d1c10e0d571

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientKerIffFullLattices
import Definitions.hex_0d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopDataOfSlotHyps
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_b6.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedActionEqTwistedCoefficientsCocycleIffStatement
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteModuleKilledByPowOfNotIsUnitStatement
import Definitions.hex_79.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleClassAdmissibleStatement
import Definitions.hex_24.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientExtensionIffAdmissibleExtStatement
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantIsoTransportCocyclesExtensionsStatement
import Definitions.hex_55.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivStableLatticeIntegralCharacterStatement
import Definitions.hex_95.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataDualExactStatement
import Definitions.hex_b4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardHodgeTateJumpsCrystallineEqDimStatement
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumericalGaloisDataLocalSituationStatement
import Definitions.hex_80.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactLocalConditionsTopCore
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.TopDict
open ReciprocityTheory.Def (Z1 B1 H1)
open TensorProduct
namespace GlobalTheory.TopDict
theorem _root_.solution {O G M : Type} [CommRing O] [Group G] [AddCommGroup M] [Module O M]
    (π : Representation O G M) (z : G → M) : z ∈ B1 π ⊤ ↔ ∃ m, ∀ g, z g = π g m - m := by
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, fun g => rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Submodule.mem_top, funext fun g => (hm g).symm⟩
end GlobalTheory.TopDict
