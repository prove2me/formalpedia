-- Prove2me | solution 1 for GlobalTheory.Pass.FinDesc.cocycle_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:09:56.834448+00:00
-- url     : https://prove2.me/submissions/fd250aab-5289-405f-bd1c-44eedee5e287

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
omit [IsTopologicalRing LL]
namespace GlobalTheory.Pass.FinDesc
theorem _root_.solution (A W : GRep G Qp LL O) (j : W.V →ₗ[LL] A.V) (hj : Function.Injective j)
    (he : ∀ g v, j (W.ρ g v) = A.ρ g (j v)) (x : A.V) (f : G → W.V) (hf : ∀ g, j (f g) = A.ρ g x - x) :
    f ∈ continuousCocycles W.ρ := by
  refine ⟨?_, fun g h => hj ?_⟩
  · obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
    have : f = fun g => r (A.ρ g x + -x) := by
      funext g
      rw [← sub_eq_add_neg, ← hf]
      exact (LinearMap.congr_fun hr (f g)).symm
    rw [this]
    haveI : ContinuousSMul LL W.V := IsModuleTopology.toContinuousSMul LL _
    exact (IsModuleTopology.continuous_of_linearMap r).comp ((A.cont x).add continuous_const)
  · rw [map_add, he, hf, hf, hf, map_mul, map_sub, Module.End.mul_apply]
    abel
end GlobalTheory.Pass.FinDesc
