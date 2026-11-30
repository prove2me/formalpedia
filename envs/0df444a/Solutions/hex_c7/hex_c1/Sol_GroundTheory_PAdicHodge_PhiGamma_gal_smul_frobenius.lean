-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiGamma.gal_smul_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:18.791906+00:00
-- url     : https://prove2.me/submissions/cfcabf41-92dc-4ec9-811a-d6f6b9cd614e

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Theorems.hex_2f.hex_6a.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_wc_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiGamma
variable (p : ℕ) [hp : Fact p.Prime]
variable {p} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.PhiGamma
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : WC p) :
    σ • WittVector.frobenius x = WittVector.frobenius (σ • x) := by
  ext n
  rw [gal_smul_wc_coeff, WittVector.frobenius_eq_map_frobenius, WittVector.map_coeff,
    WittVector.map_coeff, gal_smul_wc_coeff, frobenius_def, frobenius_def, smul_pow']
end GroundTheory.PAdicHodge.PhiGamma
