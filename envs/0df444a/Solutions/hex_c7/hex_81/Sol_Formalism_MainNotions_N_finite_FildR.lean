-- Prove2me | solution 1 for Formalism.MainNotions.N.finite_FildR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:34.642682+00:00
-- url     : https://prove2.me/submissions/a7c35b66-ea15-4185-acb5-e072146b4d2f

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_d3.hex_59.Thm_Formalism_MainNotions_N_finite_DdR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL V]
namespace Formalism.MainNotions.N
theorem _root_.solution (h : IsDR PD ρ) (τ : K →ₐ[Qp] LL) (a : ℤ) : Module.Finite LL ↥(FildR PD ρ τ a) := by
  haveI := finite_DdR PD ρ h
  have hle : FildR PD ρ τ a ≤ DdR PD ρ := fun x hx => (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).1
  first
    | exact Submodule.finiteDimensional_of_le hle
    | exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end Formalism.MainNotions.N
