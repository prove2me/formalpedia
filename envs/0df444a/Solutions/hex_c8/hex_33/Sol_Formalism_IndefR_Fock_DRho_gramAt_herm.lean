-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.gramAt_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:46:38.533586+00:00
-- url     : https://prove2.me/submissions/adf43752-563a-4f2d-b216-9e59c08813cb

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_46.hex_6a.Thm_Formalism_IndefR_Datum_Brg_gram_herm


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
theorem _root_.solution (W : HSp D) (ρ : D.what₂.Tau) : (gramAt D W ρ)ᴴ = gramAt D W ρ := by
  ext i j
  rw [Matrix.conjTranspose_apply, gramAt, Matrix.map_apply, Matrix.map_apply,
    show star (tauE D ρ (W.gram j i)) = tauE D ρ (star (W.gram j i)) from (Eqv.tauE_star D ρ _).symm,
    ← Matrix.conjTranspose_apply, Brg.gram_herm]
end Formalism.IndefR.Fock.DRho
