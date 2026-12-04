-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolyNilGrad.polyNilPath_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:30:10.175391+00:00
-- url     : https://prove2.me/submissions/366db1b7-8536-4c8a-bdf3-c530ed70dc4b

import Mathlib
import Definitions.hex_36.hex_5f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_AbsoluteL2Bound
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_06.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_AffineGL_GenSpace
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Definitions.hex_ef.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
import Definitions.hex_a0.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Theorems.hex_d8.hex_95.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_exists_monic_trace
import Theorems.hex_28.hex_be.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_glRel_Eb
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_actM_grading
import Theorems.hex_19.hex_23.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_exists_sum_of_mem_upperImg
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_15.hex_06.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_coeff
import Theorems.hex_03.hex_27.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_eval
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_monic
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_isIntegral_coeff_of_shifted_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyNilGrad
open Formalism.REAL (GlRel qdet)
open GlobalTheory.SmGL (stdBlocks modExp blk)
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks (sumPoly sumPoly_monic sumPoly_coeff sumPoly_eval)
open GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks (isIntegral_coeff_of_shifted_prod)
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
local notation "aM" => ReciprocityTheory.ChartRestriction.DS.actM
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PolyNilGrad
theorem _root_.solution (hB : Basis) (hC : ConjQdet) : CompanionTheory.RgExh.Dec.L.PolyNilPath := by
  intro n ε X χ A hχ hA
  obtain ⟨B⟩ := hB n ε A hA
  obtain ⟨k, hk⟩ := hχ
  obtain ⟨q, hqm, hq⟩ := exists_monic_trace (dims n B.j) B.hj (Eb X B) (glRel_Eb X B) (Formalism.QuantumDeterminants.capP χ)
    (fun Y => ⟨k, by
      have e : qdet (Eb X B) (Y + ((n : ℂ) - 1) / 2) = qdet X.E (Y + ((n : ℂ) - 1) / 2) :=
        hC n X B.U B.Ui B.hU B.hUi _
      rw [e]
      exact hk Y⟩) ![-1, 0, 1]
  refine ⟨q, hqm, fun u => ?_⟩
  have h := hq u
  rw [← actM_grading X B] at h
  exact exists_sum_of_mem_upperImg X B h
end GlobalTheory.CompanionTheory.PolyNilGrad
