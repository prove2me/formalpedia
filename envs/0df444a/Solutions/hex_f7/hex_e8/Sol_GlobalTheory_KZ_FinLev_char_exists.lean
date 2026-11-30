-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.char_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:53:27.103534+00:00
-- url     : https://prove2.me/submissions/ca0abed2-ffd3-4073-9a14-fd761e756ac7

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_24.hex_12.Thm_GlobalTheory_KZ_FinLev_diff_comp
import Theorems.hex_5c.hex_7c.Thm_GlobalTheory_KZ_FinLev_eqOn_of_eventually
import Theorems.hex_24.hex_41.Thm_GlobalTheory_KZ_FinLev_comp_ne_zero
import Theorems.hex_73.hex_d2.Thm_GlobalTheory_KZ_FinLev_exists_both_ne_zero
import Theorems.hex_23.hex_be.Thm_GlobalTheory_KZ_FinLev_comp_eventually
import Theorems.hex_d2.hex_9c.Thm_GlobalTheory_KZ_FinLev_const_of_pow_eq
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_b5.hex_6e.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {M m : ℕ} (hm : 0 < m)
    {f : X.K} (hf : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) f = f) {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a Hs) (hb : DifferentiableOn ℂ b Hs) (hab : X.an f * (b : Mero) ^ m = (a : Mero) ^ m)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Hs) (hz₂ : z₂ ∈ Hs) (h₁ : a z₁ ≠ 0) (h₂ : b z₂ ≠ 0)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma M) : ∃ ζ : ℂ, ζ ^ m = 1 ∧ RootRel a b γ ζ := by
  obtain ⟨φ, -, hφ, -⟩ := X.an_exp f
  have E1 : ∀ᶠ z in codiscreteWithin Hs, φ z * b z ^ m = a z ^ m := by
    rw [hφ, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at hab
    filter_upwards [hab] with z hz
    simpa using hz
  have E2 : ∀ᶠ z in codiscreteWithin Hs, φ z = φ (mob (ofSL γ) z) := by
    have h := X.an_sl (ofSL γ) f φ hφ
    rw [hf γ hγ, hφ] at h
    exact Filter.Germ.coe_eq.1 h
  have E3 := comp_eventually γ E1
  have hu := (diff_comp ha γ).mul hb
  have hv := ha.mul (diff_comp hb γ)
  have hpow : ∀ z ∈ Hs, (fun z => (a (mob (ofSL γ) z) * b z) ^ m) z = (fun z => (a z * b (mob (ofSL γ) z)) ^ m) z :=
    eqOn_of_eventually (hu.pow m) (hv.pow m) (by
      filter_upwards [E1, E2, E3] with z e1 e2 e3
      beta_reduce at e3 ⊢
      linear_combination (-(b z) ^ m) * e3 + (b (mob (ofSL γ) z)) ^ m * e1 -
        ((b (mob (ofSL γ) z)) ^ m * (b z) ^ m) * e2)
  obtain ⟨w₂, hw₂, e₂⟩ := comp_ne_zero hz₂ h₂ γ
  obtain ⟨z₀, hz₀, n1, n2⟩ := exists_both_ne_zero ha (diff_comp hb γ) hz₁ hw₂ h₁ e₂
  exact const_of_pow_eq hu hv hm hpow hz₀ (mul_ne_zero n1 n2)
end GlobalTheory.KZ.FinLev
