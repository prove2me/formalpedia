-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.dRho_quasi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:39.015672+00:00
-- url     : https://prove2.me/submissions/6bc2dddb-2dbb-468a-9b5a-a3bc7dc1425b

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_44.hex_f3.Thm_Formalism_IndefR_Fock_DRho_hasFDerivAt_G
import Theorems.hex_e4.hex_d4.Thm_Formalism_IndefR_Fock_DRho_hasDerivAt_dRho
import Theorems.hex_91.hex_7d.Thm_Formalism_IndefR_Fock_DRho_heis_quasi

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
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hLine : LineAtExists D) (τ : D.what₂.Tau)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (w : WO S T) :
    dRho (heisO ψ S T) (Eqv.thetaC D) τ z f (ratW T S γ + w) =
      ψ (-(symplOH S T (ratW T S γ) w)) * dRho (heisO ψ S T) (Eqv.thetaC D) τ z f w := by
  have e : (fun t : ℝ => heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f (ratW T S γ + w)) =
      fun t => ψ (-(symplOH S T (ratW T S γ) w)) * heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f w := by
    funext t
    exact heis_quasi hf _ γ w
  show deriv _ 0 = _
  rw [e]
  exact ((hasDerivAt_dRho hψ hLine τ z w (hasFDerivAt_G hf w 0).differentiableAt).const_mul _).deriv
end Formalism.IndefR.Fock.DRho
