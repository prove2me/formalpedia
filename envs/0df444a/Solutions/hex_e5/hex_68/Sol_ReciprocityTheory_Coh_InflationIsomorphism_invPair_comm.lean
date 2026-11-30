-- Prove2me | solution 1 for ReciprocityTheory.Coh.InflationIsomorphism.invPair_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:26.321051+00:00
-- url     : https://prove2.me/submissions/32253a4d-faf9-4b1e-964f-57b5d163aae3

import Definitions.hex_9b.hex_fe.Def_ReciprocityTheory_GroupCohomology_InfIsoA
import Definitions.hex_a1.hex_d8.Def_ReciprocityTheory_GroupCohomology_InfIsoB
import Theorems.hex_8c.hex_e2.Thm_ReciprocityTheory_Coh_InflationIsomorphism_invPair_u

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx Function Topology
noncomputable section
universe u
open ReciprocityTheory.Coh.InflationIsomorphism
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {N : Subgroup G} [N.Normal]
namespace ReciprocityTheory.Coh.InflationIsomorphism
theorem _root_.solution {A B : TRep R G} {QA : TRep R (G ⧸ N)} {PA : Pair QA A} {QB : TRep R (G ⧸ N)}
    {PB : Pair QB B} [DiscreteTopology A.V] (hA : IsInvRep A N QA PA) (hB : IsInvRep B N QB PB)
    (a : A.V →ₗ[R] B.V) (ha : ∀ g m, a (A.rho g m) = B.rho g (a m)) (hac : Continuous a) (n : ℕ)
    (x : QA.coch.X n) :
    PB.hom.f n ((invPair hA hB a ha).hom.f n x) = (Pair.ofMap a hac ha).hom.f n (PA.hom.f n x) := by
  refine Subtype.ext (funext fun g => ?_)
  show PB.u ((invPair hA hB a ha).u (x.1 fun i => (invPair hA hB a ha).φ (PB.φ (g i)))) =
    a (PA.u (x.1 fun i => PA.φ (g i)))
  rw [invPair_u, hA.1, hB.1]
  rfl
end ReciprocityTheory.Coh.InflationIsomorphism
