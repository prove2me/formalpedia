-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.splitDict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:50.48293+00:00
-- url     : https://prove2.me/submissions/7ea4b51c-c8e9-4382-b1e8-e0218ac77e68

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Theorems.hex_cb.hex_aa.Thm_GlobalTheory_SplitHeckeLabel_splitLab_pairwise
import Theorems.hex_4c.hex_c3.Thm_GlobalTheory_SplitHeckeLabel_suppF_inv
import Theorems.hex_a1.hex_8a.Thm_GlobalTheory_SplitHeckeLabel_divAt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitHeckeLabel
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (J : Set (GA D V)) (χ : GA D V → ℂ)
    (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))), SplitDict (V := V) J χ Sb := by
  intro D V J χ Sb P k R h
  obtain ⟨e, ϖ, α, hS, he, hϖ, hϖ2, hk, hJ, hχ, hα, hR, hC⟩ := h
  exact ⟨e, e + cA D e, ϖ, α⁻¹, hS, Or.inl ⟨he, rfl⟩, hϖ, hϖ2, splitLab_pairwise _ _, hJ, hχ,
    suppF_inv V _ α hα.2.1, divAt_inv V e P he ϖ hϖ hϖ2 k hk α hα, hR, hC⟩
end GlobalTheory.SplitHeckeLabel
