-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitSemisimple.orbit_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:09.179408+00:00
-- url     : https://prove2.me/submissions/14a7e5a6-eacd-4d8f-8855-6bfebab534f0

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_64.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrbitFinite
import Definitions.hex_76.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitarySemisimple
import Theorems.hex_c8.hex_27.Thm_UpperTheory_Reformulated_B_Qf32_orbit_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitSemisimple
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.UnitSemisimple
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (K : Subgroup G) (hK : IsCompact (K : Set G)) (w : V)
    (hS : IsOpen {g : G | ρ g w = w}) : {x : V | ∃ k ∈ K, ρ k w = x}.Finite :=
  _root_.UpperTheory.Reformulated.B.Qf32.orbit_finite ρ K hK w hS
end GlobalTheory.CompanionTheory.UnitSemisimple
