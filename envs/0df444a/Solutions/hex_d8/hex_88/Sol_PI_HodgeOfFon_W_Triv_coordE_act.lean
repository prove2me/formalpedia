-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.coordE_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:26.046874+00:00
-- url     : https://prove2.me/submissions/31781c77-50a7-4733-a609-8863f2951cde

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_78.hex_56.Thm_PI_HodgeOfFon_W_Triv_actdR_smul
import Theorems.hex_26.hex_3e.Thm_PI_HodgeOfFon_W_Triv_coordE_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable [DecidableEq (Basis.ofVectorSpaceIndex Qp V)]
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x) (g : G)
    (x : V ⊗[Qp] BdR) (i) :
    coordE V (actVdR PD ρ g x) i = PD.actdR g (coordE V x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v β =>
    rw [actVdR, TensorProduct.AlgebraTensorModule.map_tmul, hρ, coordE_tmul, coordE_tmul]
    exact (actdR_smul PD g _ β).symm
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
end PI.HodgeOfFon.W.Triv
