-- Prove2me | solution 1 for GlobalTheory.EisRes.CentralEig.norm_foldr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:24:29.410391+00:00
-- url     : https://prove2.me/submissions/9eb1a87b-898f-4305-8a8b-4a9281dfb99d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactRightTranslate
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_82.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegionTwo
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_EisRes_CentralEig_foldr_left
import Theorems.hex_f0.hex_f8.Thm_GlobalTheory_EisRes_CentralEig_ht_right
import Theorems.hex_af.hex_5e.Thm_GlobalTheory_EisRes_CentralEig_exists_iwa
import Theorems.hex_b1.hex_40.Thm_GlobalTheory_EisRes_CentralEig_pow_left
import Theorems.hex_67.hex_86.Thm_GlobalTheory_EisRes_CentralEig_isSm_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRes GlobalTheory.EisRes.CentralEig
open GlobalTheory.UAut GlobalTheory.WeakHolFamily
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {x : Matrix (Fin n) (Fin 1) E} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
  {h : GAd σ J → ℝ}
variable (hI : IsIwaHtG σ J x L a h)
include hI
namespace GlobalTheory.EisRes.CentralEig
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hc : Continuous h)
    (hK : IsCompact (levelAll σ J L a : Set (GAd σ J))) (t : ℂ) (l : List (ℝ → GAd σ J))
    (hl : ∀ γ ∈ l, IsRealLine σ J γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖l.foldr lineDer (fun g => (h g : ℂ) ^ t) g‖ ≤ C * ‖(h g : ℂ) ^ t‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((isSm_pow hI hCM hJ hc t).2 l hl).continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 1 (one_mem _)), fun g => ?_⟩
  obtain ⟨p, k, hk, rfl⟩ := exists_iwa hI g
  rw [foldr_left (φ := fun g => (h g : ℂ) ^ t) (pow_left hI p.2 t), norm_mul, ht_right hI _ hk, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB k hk) (norm_nonneg _)
end GlobalTheory.EisRes.CentralEig
