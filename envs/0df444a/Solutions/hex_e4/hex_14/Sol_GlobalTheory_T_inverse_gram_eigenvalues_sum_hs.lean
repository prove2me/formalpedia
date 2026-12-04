-- Prove2me | solution 1 for GlobalTheory.T.inverse_gram_eigenvalues_sum_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:17.950472+00:00
-- url     : https://prove2.me/submissions/f520716a-f851-47f2-bcde-e64bbd306f1f

import Mathlib
import Definitions.hex_d2.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHs
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Theorems.hex_97.hex_3b.Thm_GlobalTheory_CompanionTheory_UGeo_specpos_inv_eigenvalues


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (g : S7.UJ ε) (hT : ((S7.toM g⁻¹)ᴴ * S7.toM g⁻¹).IsHermitian), (∀ i, 0 < hT.eigenvalues i) ∧ ∑ i, hT.eigenvalues i = Formalism.REAL.hs (S7.toM g) := by
  first | exact @GlobalTheory.CompanionTheory.UGeo.specpos_inv_eigenvalues | exact GlobalTheory.CompanionTheory.UGeo.specpos_inv_eigenvalues | (intros; apply GlobalTheory.CompanionTheory.UGeo.specpos_inv_eigenvalues <;> assumption)
end _root_.GlobalTheory.T
