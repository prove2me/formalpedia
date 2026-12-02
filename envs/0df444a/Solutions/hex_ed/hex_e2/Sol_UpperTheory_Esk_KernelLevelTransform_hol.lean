-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:04.058722+00:00
-- url     : https://prove2.me/submissions/28d119fb-89c0-468b-9f9b-7a084e260e22

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_d1.hex_83.Thm_UpperTheory_Esk_KernelLevelTransform_kap_sum
import Theorems.hex_65.hex_66.Thm_UpperTheory_Esk_KernelLevelTransform_near_bd
import Theorems.hex_b2.hex_9a.Thm_UpperTheory_Esk_KernelLevelTransform_hol_tsum
import Theorems.hex_a9.hex_80.Thm_UpperTheory_Esk_KernelLevelTransform_tm_hol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hB : B1b) (hC : B1c) (hS : KapSum) (hI : KapInt) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) (x : Gf)
    (z : X I) (v : I) : Hol1 fun t => D.Kern k y (Function.update z v t, x) := by
  obtain ⟨C, hC'⟩ := kap_sum D hD hC hS k hk y
  refine hol_tsum (fun (γ : PG F) t => tm D k y.1 y.2 (Function.update z v t, x) γ.out)
    (fun γ => tm_hol D hB k y.1 y.2 x γ.out z v) fun t₀ => ?_
  obtain ⟨U, hU, hz₀, M, hM⟩ := near_bd D hD hB hC hI k hk y x (Function.update z v t₀)
  exact ⟨(fun t => Function.update z v t) ⁻¹' U, hU.preimage (continuous_const.update v continuous_id), hz₀, _,
    (hC' ((x : Gf) : Gf ⧸ D.H) _).1.mul_right M, fun γ t ht => hM _ ht γ⟩
end UpperTheory.Esk.KernelLevelTransform
