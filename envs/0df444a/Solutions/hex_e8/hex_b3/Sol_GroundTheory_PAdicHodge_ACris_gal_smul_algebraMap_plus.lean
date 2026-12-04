-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.gal_smul_algebraMap_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:59.84148+00:00
-- url     : https://prove2.me/submissions/a330c94d-ab51-44ef-ba54-cd4ceaf2e32e

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Theorems.hex_fe.hex_23.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_plus_def
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def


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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : ACris ℂ_[p] p) :
    σ • algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) x =
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (σ • x) := by
  rw [gal_smul_plus_def, galPlus_algebraMap, gal_smul_def]
end GroundTheory.PAdicHodge.ACris
