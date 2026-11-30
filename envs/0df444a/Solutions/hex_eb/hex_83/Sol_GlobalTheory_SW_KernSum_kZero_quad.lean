-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.kZero_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:30.567805+00:00
-- url     : https://prove2.me/submissions/8cca5163-cea3-45d4-8eae-ead01ae9fcad

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_SW_KernSym_kZero_eq
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {σ : Type}
variable [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W]
namespace GlobalTheory.SW.KernSum
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
    (idx : Fin g ≃ X.Ψ × Fin r) (x₁ x₂ : Frame X.Ψ r) :
    ∃ (A : ℂ) (B : ((Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ)) →ₗ[ℂ]
      ((Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ)) →ₗ[ℂ] ℂ),
      ∀ p, kZero X idx x₁ x₂ p.1 p.2 = A * cexp (B p p) := by
  have ha (τ) (z w z' w' : Fin g → ℂ) : KernSym.mixV X idx τ (z + z') (w + w') =
      KernSym.mixV X idx τ z w + KernSym.mixV X idx τ z' w' := by
    funext a; simp only [KernSym.mixV, Pi.add_apply]; split_ifs <;> rfl
  have hs (τ) (c : ℂ) (z w : Fin g → ℂ) : KernSym.mixV X idx τ (c • z) (c • w) =
      c • KernSym.mixV X idx τ z w := by
    funext a; simp only [KernSym.mixV, Pi.smul_apply]; split_ifs <;> rfl
  refine ⟨∏ τ : X.Ψ, (((aLin X x₁ x₂ τ).det * (aAnti X x₁ x₂ τ).det) ^ (n / 2))⁻¹,
    LinearMap.mk₂ ℂ (fun p q => ∑ τ : X.Ψ, Real.pi * ∑ k,
    KernSym.mixV X idx τ (p.2 k) (p.1 k) ⬝ᵥ KernSym.kM X x₁ x₂ τ *ᵥ
      KernSym.mixV X idx τ (q.1 k) (q.2 k)) ?_ ?_ ?_ ?_, fun p => ?_⟩
  rotate_right
  · rw [KernSym.kZero_eq, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rfl
  · intro p p' q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ha, add_dotProduct,
      Finset.sum_add_distrib, mul_add]
  · intro c p q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hs, smul_dotProduct, smul_eq_mul,
      Finset.mul_sum, mul_left_comm c]
  · intro p q q'
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ha, mulVec_add, dotProduct_add,
      Finset.sum_add_distrib, mul_add]
  · intro c p q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hs, mulVec_smul, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum, mul_left_comm c]
end GlobalTheory.SW.KernSum
