-- Prove2me | solution 1 for GlobalTheory.T.symplectic_generator_preserves_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:50:54.773222+00:00
-- url     : https://prove2.me/submissions/297b835e-374b-441f-a37a-ee1ba6de3e13

import Mathlib
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_70.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesFormStatement
import Theorems.hex_05.hex_a0.Thm_GlobalTheory_AdelicSvN_closure_gens_symp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F),
    g ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ) →
    (∀ v w : κ ⊕ κ → F, ((g *ᵥ v) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ w) ∘ Sum.inr) - ((g *ᵥ w) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ v) ∘ Sum.inr) =
      (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) - (w ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)) ∧ Function.Surjective fun v : κ ⊕ κ → F => g *ᵥ v := by
  first | exact @GlobalTheory.AdelicSvN.closure_gens_symp | exact GlobalTheory.AdelicSvN.closure_gens_symp | (intros; apply GlobalTheory.AdelicSvN.closure_gens_symp <;> assumption)
