-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.hilbert_schmidt_triple_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:42:48.35061+00:00
-- url     : https://prove2.me/submissions/e37df6b5-c5e3-4021-8745-b183f125d857

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Definitions.hex_2a.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBoundStatement
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Definitions.hex_83.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjectionsStatement
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
import Theorems.hex_48.hex_50.Thm_GlobalTheory_CompanionTheory_UGeo_hs_mul_le
import Theorems.hex_ad.hex_ba.Thm_GlobalTheory_CompanionTheory_UGeo_hs_nonneg
import Theorems.hex_f7.hex_a5.Thm_GlobalTheory_GaugeSubLip_hs_nonneg
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
open scoped Pointwise
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution (U V W : Matrix (Fin n) (Fin n) ℂ) : hs (U * V * W) ≤ hs U * hs V * hs W :=
  (hs_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hs_mul_le _ _) (hs_nonneg _))
end GlobalTheory.CompanionTheory.UGeo
