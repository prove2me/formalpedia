-- Prove2me | solution 1 for GlobalTheory.DetInv.Duality.exists_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:46.977152+00:00
-- url     : https://prove2.me/submissions/b7e1a2eb-1a25-4060-b77e-ef31e0c58e25

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExactStatement
import Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtensionStatement
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPointStatement
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependent
import Definitions.hex_f5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspaces
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibility
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.Duality
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] {h q : ℕ}
omit [Module O V] [IsScalarTower O C V]
namespace GlobalTheory.DetInv.Duality
theorem _root_.solution (B : V →ₗ[C] V →ₗ[C] C)
    (rep : ∀ F : V →ₗ[C] C, ∃ x, ∀ w, B w x = F w) (z : Fin q → V) (hz : LinearIndependent C z) :
    ∃ x : Fin q → V, ∀ i j, B (z i) (x j) = if i = j then 1 else 0 := by
  have : ∀ j, ∃ x, ∀ i, B (z i) x = if i = j then 1 else 0 := by
    intro j
    obtain ⟨F, hF⟩ := LinearMap.exists_extend ((Module.Basis.span hz).coord j)
    obtain ⟨x, hx⟩ := rep F
    refine ⟨x, fun i => ?_⟩
    have := LinearMap.congr_fun hF (Module.Basis.span hz i)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at this
    rw [hx, this]
  choose x hx using this
  exact ⟨x, fun i j => hx j i⟩
end GlobalTheory.DetInv.Duality
