-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.whittaker_support_tilde_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:24.327194+00:00
-- url     : https://prove2.me/submissions/edfef9ef-c8be-4630-8a8f-969fd660f9ae

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_78.hex_64.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_isCuspidal_comp_invT
import Theorems.hex_ee.hex_6c.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_isFunctional_comp_invT
import Theorems.hex_a3.hex_eb.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_isLevelOne_inv
import Theorems.hex_77.hex_62.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_mem_fixed_comp_invT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
open PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
theorem _root_.solution {m : ℕ}
    (hA1 : ∀ (π : IrrRep (GL (Fin (m + 1)) k)), IsCuspidal π.ρ → ∀ (ψ : AddChar k Circle), IsLevelOne ψ →
      ∀ (l : Module.Dual ℂ π.V), IsFunctional ψ π.ρ l → ∀ v ∈ fixed π.ρ (KOne k (Fin (m + 1))),
        ∀ g : GL (Fin m) k, l (π.ρ (corner g) v) ≠ 0 → valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1)
    (π : IrrRep (GL (Fin (m + 1)) k)) (hπ : IsCuspidal π.ρ)
    (ψ : AddChar k Circle) (hψ : IsLevelOne ψ) (l : Module.Dual ℂ π.V) (hl : IsFunctional ψ π.ρ l)
    (v : π.V) (hv : v ∈ fixed π.ρ (KOne k (Fin (m + 1)))) (g : GL (Fin m) k)
    (hg : l (π.ρ (tilde (corner g)) v) ≠ 0) : valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1 := by
  refine hA1 (compInvT π) (isCuspidal_comp_invT hπ) ψ⁻¹ (isLevelOne_inv hψ) (l ∘ₗ π.ρ (longElt (m + 1) k))
    (isFunctional_comp_invT ψ π.ρ l hl) v (mem_fixed_comp_invT hv) g ?_
  show l (π.ρ (longElt (m + 1) k) (π.ρ (GlobalTheory.CuspRep.invT (m + 1) k (corner g)) v)) ≠ 0
  rwa [tilde, map_mul] at hg
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
