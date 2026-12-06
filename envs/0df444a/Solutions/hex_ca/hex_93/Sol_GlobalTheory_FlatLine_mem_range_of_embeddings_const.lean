-- Prove2me | solution 1 for GlobalTheory.FlatLine.mem_range_of_embeddings_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:56.91173+00:00
-- url     : https://prove2.me/submissions/a349aa83-3d03-4cb5-becf-4d18d940780f

import Mathlib
import Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfNormConst
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountableFractionRingMvPolynomial
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_3e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightZeroConstFrameValueMemCoeffRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3c.hex_cf.Thm_GlobalTheory_FlatLine_isAlgebraic_of_norm_const
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_06.hex_8e.Thm_GlobalTheory_nonempty_algHom_complex_of_countable
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open IntermediateField
namespace GlobalTheory.FlatLine
theorem _root_.solution {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Countable Ω] [Algebra K Ω]
    [Algebra K ℂ] (P₀ : Ω →ₐ[K] ℂ) {b : Ω} {a : ℂ} (h : ∀ P : Ω →ₐ[K] ℂ, P b = a) :
    a ∈ (algebraMap K ℂ).range := by
  have hb : IsIntegral K b :=
    (isAlgebraic_of_norm_const P₀ fun P => by rw [h P, h P₀]).isIntegral
  haveI : FiniteDimensional K K⟮b⟯ := adjoin.finiteDimensional hb
  have key : ∀ ψ : K⟮b⟯ →ₐ[K] ℂ, ψ (AdjoinSimple.gen K b) = a := fun ψ => by
    letI : Algebra K⟮b⟯ ℂ := ψ.toRingHom.toAlgebra
    obtain ⟨Q⟩ := GlobalTheory.nonempty_algHom_complex_of_countable K⟮b⟯ Ω
    let P : Ω →ₐ[K] ℂ := { Q.toRingHom with
      commutes' := fun k => (Q.commutes (algebraMap K K⟮b⟯ k)).trans (ψ.commutes k) }
    rw [← h P]
    exact (Q.commutes (AdjoinSimple.gen K b)).symm
  have hsub : Subsingleton (K⟮b⟯ →ₐ[K] ℂ) := ⟨fun ψ χ =>
    (adjoin.powerBasis hb).algHom_ext (by rw [adjoin.powerBasis_gen, key, key])⟩
  have h1 : Module.finrank K K⟮b⟯ = 1 := by
    have h2 := AlgHom.card K K⟮b⟯ ℂ
    have h3 : Fintype.card (K⟮b⟯ →ₐ[K] ℂ) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    have h4 : 0 < Module.finrank K K⟮b⟯ := Module.finrank_pos
    omega
  obtain ⟨k, hk⟩ := mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 h1)
  exact ⟨k, by rw [← h P₀, ← hk, P₀.commutes]⟩
end GlobalTheory.FlatLine
