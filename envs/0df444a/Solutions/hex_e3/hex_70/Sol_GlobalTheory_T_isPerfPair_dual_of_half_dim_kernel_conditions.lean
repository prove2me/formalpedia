-- Prove2me | solution 1 for GlobalTheory.T.isPerfPair_dual_of_half_dim_kernel_conditions
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:19:04.488504+00:00
-- url     : https://prove2.me/submissions/b7380dbc-3477-42cc-b665-a3d2c6357cb1

import Mathlib
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfPairDualOfHalfDimKernelConditions
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfPairDualOfHalfDimKernelConditionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

namespace P2M_e37059cf

theorem inj_of_conditions {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (g : ℕ)
    (φ : V →ₗ[k] W →ₗ[k] k) (V0 : Submodule k V) (W0 : Submodule k W)
    (hV0 : Module.finrank k V0 = g) (hW0 : Module.finrank k W0 = g)
    (hW : Module.finrank k W = 2 * g)
    (H1 : ∀ x, (∀ y ∈ W0, φ x y = 0) → x ∈ V0) (H2 : ∀ y, (∀ x ∈ V0, φ x y = 0) → y ∈ W0) :
    Function.Injective φ := by
  have hK : (V0.map φ).dualCoannihilator ≤ W0 := by
    intro y hy
    apply H2
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hy
    exact hy (φ x) (Submodule.mem_map_of_mem hx)
  have h1 : Module.finrank k (V0.map φ) + Module.finrank k (V0.map φ).dualCoannihilator = 2 * g := by
    rw [← hW]
    exact Subspace.finrank_add_finrank_dualCoannihilator_eq (V0.map φ)
  have h2 : Module.finrank k (V0.map φ).dualCoannihilator ≤ g := by
    rw [← hW0]
    exact Submodule.finrank_mono hK
  have h3 : Module.finrank k (V0.map φ) + Module.finrank k (LinearMap.ker (φ.domRestrict V0)) = g := by
    rw [← hV0, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hker : Module.finrank k (LinearMap.ker (φ.domRestrict V0)) = 0 := by omega
  have hker' : LinearMap.ker (φ.domRestrict V0) = ⊥ := Submodule.finrank_eq_zero.1 hker
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hxV0 : x ∈ V0 := H1 x (fun y _ => by rw [hx]; rfl)
  have hmem : (⟨x, hxV0⟩ : V0) ∈ LinearMap.ker (φ.domRestrict V0) := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    exact hx
  rw [hker'] at hmem
  have h0 := (Submodule.mem_bot k).1 hmem
  exact congrArg Subtype.val h0

end P2M_e37059cf

theorem solution : ∀ (k : Type) [Field k] (M N : Type 1) [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [FiniteDimensional k M] [FiniteDimensional k N] (F : Submodule k M) (F' : Submodule k N) (g : ℕ), Module.finrank k M = 2 * g → Module.finrank k N = 2 * g → Module.finrank k F = g → Module.finrank k F' = g → ∀ φ : Module.Dual k M →ₗ[k] Module.Dual k N →ₗ[k] k, (∀ x, (∀ y ∈ F'.dualAnnihilator, φ x y = 0) → x ∈ F.dualAnnihilator) → (∀ y, (∀ x ∈ F.dualAnnihilator, φ x y = 0) → y ∈ F'.dualAnnihilator) → φ.IsPerfPair := by
  intro k _ M N _ _ _ _ _ _ F F' g hM hN hF hF' φ H1 H2
  have hV0 : Module.finrank k F.dualAnnihilator = g := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq F
    omega
  have hW0 : Module.finrank k F'.dualAnnihilator = g := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq F'
    omega
  have hVd : Module.finrank k (Module.Dual k M) = 2 * g := by
    rw [Subspace.dual_finrank_eq, hM]
  have hWd : Module.finrank k (Module.Dual k N) = 2 * g := by
    rw [Subspace.dual_finrank_eq, hN]
  apply LinearMap.IsPerfPair.of_injective
  · exact P2M_e37059cf.inj_of_conditions g φ _ _ hV0 hW0 hWd H1 H2
  · refine P2M_e37059cf.inj_of_conditions g φ.flip _ _ hW0 hV0 hVd ?_ ?_
    · intro y hy
      refine H2 y (fun x hx => ?_)
      have := hy x hx
      rwa [LinearMap.flip_apply] at this
    · intro x hx
      refine H1 x (fun y hy => ?_)
      have := hx y hy
      rwa [LinearMap.flip_apply] at this
