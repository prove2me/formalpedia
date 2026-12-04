-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.eR_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:01.98996+00:00
-- url     : https://prove2.me/submissions/36d46762-6090-40fc-a062-4d1c711427bc

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_e4.hex_9c.Thm_Formalism_IndefR_Fock_DRho_eM_swap
import Theorems.hex_c8.hex_33.Thm_Formalism_IndefR_Fock_DRho_gramAt_herm
import Theorems.hex_a5.hex_81.Thm_Formalism_IndefR_Fock_DRho_conj_purely_imaginary_generator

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
theorem _root_.solution (ρ : D.what₂.Tau) (x w : Matrix (Fin T.rank) (Fin S.rank) ℂ) : eR S T ρ w x = -eR S T ρ x w := eM_swap _ _ _ (gramAt_herm S ρ) (gramAt_herm T ρ) (conj_purely_imaginary_generator ρ) x w
end Formalism.IndefR.Fock.DRho
