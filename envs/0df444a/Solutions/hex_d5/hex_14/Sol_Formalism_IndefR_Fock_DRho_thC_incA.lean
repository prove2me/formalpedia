-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.thC_incA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:22:12.439966+00:00
-- url     : https://prove2.me/submissions/a8acf237-0091-4f9e-8ee9-95ec254b3027

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator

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
variable (D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (ρ : D.what₂.Tau) (e : D.host.E) : Eqv.thetaC D ρ (infPart D (incA D e)) = tauE D ρ e := by
  show Eqv.thetaC D ρ (infPart D ((1 : AF D.host.F) ⊗ₜ[D.host.F] e)) = _
  rw [infPart_tmul, map_one, Eqv.thetaC_tmul, map_one, one_mul]
end Formalism.IndefR.Fock.DRho
