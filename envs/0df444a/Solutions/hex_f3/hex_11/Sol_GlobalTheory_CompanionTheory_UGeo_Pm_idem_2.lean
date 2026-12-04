-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UGeo.Pm_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:58:26.827436+00:00
-- url     : https://prove2.me/submissions/83e6d87a-8f13-42b7-97da-3abb775798ec

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Theorems.hex_1d.hex_2b.Thm_GlobalTheory_CompanionTheory_UGeo_Pp_sub_Pm
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_CompanionTheory_UGeo_Pm_Pp
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_CompanionTheory_UGeo_A_Pm
import Theorems.hex_05.hex_bd.Thm_GlobalTheory_CompanionTheory_PSubFlag_Pp_Pm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution (hA : IsGrad ε A) : Pm A * Pm A = Pm A := by
  have e := Pp_sub_Pm (A := A)
  have h1 : Pm A * (Pp A - Pm A) = - (Pm A * Pm A) := by
    rw [Matrix.mul_sub, Pm_Pp hA, zero_sub]
  have h2 : (Pp A - Pm A) * Pm A = -Pm A := by rw [e]; exact A_Pm hA
  rw [Matrix.sub_mul, Pp_Pm hA, zero_sub] at h2
  exact neg_injective h2
end GlobalTheory.CompanionTheory.UGeo
