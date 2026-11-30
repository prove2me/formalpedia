-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.coordE_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:24:30.249413+00:00
-- url     : https://prove2.me/submissions/82aa57f9-f32e-4d70-9eaa-42caf004039f

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_d8.hex_88.Thm_PI_HodgeOfFon_W_Triv_coordE_act
import Theorems.hex_8d.hex_f5.Thm_PI_HodgeOfFon_W_Triv_mem_DdR_iff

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
theorem _root_.solution (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x) {x : V ⊗[Qp] BdR}
    (hx : x ∈ DdR PD ρ) (i) : ∃ c : K, algebraMap K BdR c = coordE V x i := by
  refine PD.invdR _ fun g => ?_
  rw [← coordE_act PD ρ hρ g x i, (mem_DdR_iff PD ρ).1 hx g]
end PI.HodgeOfFon.W.Triv
