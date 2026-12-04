-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.symplOH_real_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:06.647737+00:00
-- url     : https://prove2.me/submissions/a305636e-1180-4b27-aafd-894a2e854558

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_4b.hex_c9.Thm_Formalism_IndefR_Fock_DRho_finPart_hO
import Theorems.hex_0b.hex_9b.Thm_P2M_Formalism_IndefR_Fock_DRho_finPart_hO__3ce634c176ad
import Theorems.hex_f2.hex_e7.Thm_Formalism_IndefR_Fock_DRho_infPart_hO
import Theorems.hex_ea.hex_45.Thm_P2M_Formalism_IndefR_Fock_DRho_infPart_hO__2764c287365e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (a b : WO S T) (ha : ∀ i j, finPart D (a i j) = 0) (hb : ∀ i j, infPart D (b i j) = 0) :
    symplOH S T a b = 0 ∧ symplOH S T b a = 0 := by
  have h1 : hO S T a b = 0 := eq_zero_of_parts D _ (infPart_hO S T a b hb) (finPart_hO' S T a b ha)
  have h2 : hO S T b a = 0 := eq_zero_of_parts D _ (infPart_hO' S T b a hb) (finPart_hO S T b a ha)
  unfold symplOH symplO
  rw [h1, h2, mul_zero, map_zero, mul_zero]
  exact ⟨rfl, rfl⟩
end Formalism.IndefR.Fock.DRho
