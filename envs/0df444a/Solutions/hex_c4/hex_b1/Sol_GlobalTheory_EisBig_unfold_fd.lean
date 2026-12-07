-- Prove2me | solution 1 for GlobalTheory.EisBig.unfold_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:06:31.390602+00:00
-- url     : https://prove2.me/submissions/527cf83b-6725-4997-ba48-7e024126f464

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_1b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumnsStatement
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizerStatement
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecompositionStatement
import Definitions.hex_f9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerTrivialStatement
import Definitions.hex_76.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerDoubleCosetStatement
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermFormula
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_1d.hex_c1.Thm_GlobalTheory_Mem_PosDirichlet_tsum
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
open GlobalTheory GlobalTheory.EisBig
open GlobalTheory.EisCT
namespace GlobalTheory.EisBig
theorem _root_.solution {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] (Γ : Subgroup N) [Countable Γ] (μ : Measure N) [μ.IsHaarMeasure] (𝓕 : Set N)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (Φ : N → ℂ) (hΦ : Integrable Φ μ) :
    IntegrableOn (fun u => ∑' γ : Γ, Φ (γ.1 * u)) 𝓕 μ ∧ ∫ u in 𝓕, ∑' γ : Γ, Φ (γ.1 * u) ∂μ = ∫ u, Φ u ∂μ := by
  have hmp : ∀ γ : Γ, MeasurePreserving (fun u : N => γ.1 * u) μ μ := fun γ => measurePreserving_smul γ μ
  have hi : ∀ γ : Γ, Integrable (fun u => Φ (γ.1 * u)) μ := fun γ =>
    (hmp γ).integrable_comp_of_integrable hΦ
  have hl : ∑' γ : Γ, ∫⁻ u in 𝓕, ‖Φ (γ.1 * u)‖ₑ ∂μ = ∫⁻ u, ‖Φ u‖ₑ ∂μ :=
    (h𝓕.lintegral_eq_tsum'' (fun u => ‖Φ u‖ₑ)).symm
  have hfin : ∑' γ : Γ, ∫⁻ u in 𝓕, ‖Φ (γ.1 * u)‖ₑ ∂μ ≠ ⊤ := by
    rw [hl]; exact hΦ.2.ne
  refine ⟨⟨(AEMeasurable.tsum fun γ => (hi γ).aemeasurable.restrict).aestronglyMeasurable, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum fun γ => (hi γ).aemeasurable.restrict.enorm]
    exact lt_top_iff_ne_top.2 hfin
  · rw [integral_tsum (fun γ => (hi γ).aestronglyMeasurable.restrict) hfin, h𝓕.integral_eq_tsum'' Φ hΦ]
    rfl
end GlobalTheory.EisBig
