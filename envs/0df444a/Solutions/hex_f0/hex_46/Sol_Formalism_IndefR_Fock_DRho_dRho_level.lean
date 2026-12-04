-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.dRho_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:20.490125+00:00
-- url     : https://prove2.me/submissions/d9cff65e-e487-45ce-a8ac-ef8728e55a5f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_f8.hex_96.Thm_Formalism_IndefR_Fock_DRho_finPart_Lb
import Theorems.hex_82.hex_25.Thm_Formalism_IndefR_Fock_DRho_lineAt_eq
import Theorems.hex_ef.hex_22.Thm_Formalism_IndefR_Fock_DRho_symplOH_real_fin
import Theorems.hex_44.hex_f3.Thm_Formalism_IndefR_Fock_DRho_hasFDerivAt_G
import Theorems.hex_e4.hex_d4.Thm_Formalism_IndefR_Fock_DRho_hasDerivAt_dRho
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_d9.Thm_Formalism_IndefR_Fin_symplOH_add_left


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
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (u : WO S T)
    (hu : heisO ψ S T u f = f) (hinf : ∀ i j, infPart D (u i j) = 0) :
    heisO ψ S T u (dRho (heisO ψ S T) (Eqv.thetaC D) τ z f) = dRho (heisO ψ S T) (Eqv.thetaC D) τ z f := by
  funext x
  have key : ∀ t : ℝ, heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f x =
      ψ (symplOH S T x u) * heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f (x + u) := by
    intro t
    rw [lineAt_eq hLine]
    obtain ⟨h1, h2⟩ := symplOH_real_fin S T (Lb D _ _ (t • sg τ z)) u (finPart_Lb _) hinf
    have hf' := congrFun hu (x + Lb D _ _ (t • sg τ z))
    show ψ (symplOH S T x (Lb D _ _ (t • sg τ z))) * f (x + Lb D _ _ (t • sg τ z)) =
      ψ (symplOH S T x u) * (ψ (symplOH S T (x + u) (Lb D _ _ (t • sg τ z))) * f (x + u + Lb D _ _ (t • sg τ z)))
    rw [← hf']
    show ψ (symplOH S T x (Lb D _ _ (t • sg τ z))) *
      (ψ (symplOH S T (x + Lb D _ _ (t • sg τ z)) u) * f (x + Lb D _ _ (t • sg τ z) + u)) = _
    rw [Fin.symplOH_add_left, Fin.symplOH_add_left, h1, h2, add_zero, add_zero, add_right_comm]
    ring
  show ψ (symplOH S T x u) * deriv _ 0 = deriv _ 0
  rw [show (fun t : ℝ => heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f x) =
    fun t => ψ (symplOH S T x u) * heisO ψ S T (lineAt (Eqv.thetaC D) τ z t) f (x + u) from funext key]
  exact (((hasDerivAt_dRho hψ hLine τ z (x + u) (hasFDerivAt_G hf _ 0).differentiableAt).const_mul _).deriv).symm
end Formalism.IndefR.Fock.DRho
