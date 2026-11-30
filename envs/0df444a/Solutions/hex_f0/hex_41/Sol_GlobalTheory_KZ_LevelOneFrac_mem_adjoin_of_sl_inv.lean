-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.mem_adjoin_of_sl_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:08:18.61396+00:00
-- url     : https://prove2.me/submissions/56849544-d746-4ab5-aacc-74b3ce288a41

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_21.hex_ac.Thm_GlobalTheory_KZ_LevelOneFrac_germ_differentiableOn
import Theorems.hex_ca.hex_45.Thm_GlobalTheory_KZ_LevelOneFrac_holRep
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_KZ_LevelOneFrac_sl_eq_of_mem
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_KZ_LevelOneFrac_isAlgebraic_adjoin
import Theorems.hex_9e.hex_5a.Thm_GlobalTheory_T_slTwo_invariant_holomorphic_mem_adjoin_jInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε),
    (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ f : X.K,
    (∀ γ : SL(2, ℤ), X.sl (ofSL γ) f = f) → f ∈ IntermediateField.adjoin Ω {X.jK} := by
  intro Ω _ _ _ ε X hj f hf
  obtain ⟨y, hy0, hyi⟩ := (isAlgebraic_adjoin X f).exists_integral_multiple
  set g : X.K := (y : X.K) * f with hgdef
  have hyf : y • f = g := rfl
  rw [hyf] at hyi
  have hginv : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) g = g := fun γ => by
    rw [hgdef, map_mul, sl_eq_of_mem X y.2 γ, hf γ]
  obtain ⟨p, hpm, hpe⟩ := hyi
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := X.an_mero g
  obtain ⟨φ, hφ, hgφ⟩ := germ_differentiableOn (X.an g) a b ha hb hb0 hab
    (p.map (X.an.comp (algebraMap (Algebra.adjoin Ω {X.jK}) X.K))) (hpm.map _)
    (fun i => by rw [coeff_map]; exact holRep X hj (p.coeff i).2)
    (by rw [eval_map, ← Polynomial.hom_eval₂, hpe, map_zero])
  have hgR : g ∈ Algebra.adjoin Ω {X.jK} := GlobalTheory.T.slTwo_invariant_holomorphic_mem_adjoin_jInvariant ε X ε.injective hj g hginv ⟨φ, hφ, hgφ⟩
  have hle := IntermediateField.algebra_adjoin_le_adjoin Ω ({X.jK} : Set X.K)
  have hyL : (y : X.K) ∈ IntermediateField.adjoin Ω {X.jK} := hle y.2
  have hgL : g ∈ IntermediateField.adjoin Ω {X.jK} := hle hgR
  have hy0' : (y : X.K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hfe : f = g / y := by rw [hgdef, mul_div_cancel_left₀ _ hy0']
  rw [hfe]
  exact div_mem hgL hyL
end GlobalTheory.KZ.LevelOneFrac
