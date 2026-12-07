-- Prove2me | solution 1 for GlobalTheory.T.basis_of_congr_basis_mod_nilpotent_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:57.583548+00:00
-- url     : https://prove2.me/submissions/5e2e59e0-8be3-4c31-9675-f66352818c79

import Mathlib
import Definitions.hex_d3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisOfCongrBasisModNilpotentIdeal
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisOfCongrBasisModNilpotentIdealStatement
import Theorems.hex_ae.hex_e1.Thm_GlobalTheory_BSP_family_congr_basis_mod_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (ι : Type) (b b' : ι → M) (I : Ideal R) (n : ℕ), I ^ n = ⊥ → LinearIndependent R b → Submodule.span R (Set.range b) = ⊤ → (∀ k, b' k - b k ∈ I • (⊤ : Submodule R M)) → LinearIndependent R b' ∧ Submodule.span R (Set.range b') = ⊤ := by
  first | exact @GlobalTheory.BSP.family_congr_basis_mod_nilpotent | exact GlobalTheory.BSP.family_congr_basis_mod_nilpotent | (intros; apply GlobalTheory.BSP.family_congr_basis_mod_nilpotent <;> assumption)
end _root_.GlobalTheory.T
