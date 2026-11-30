-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.KTP.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:41:58.358727+00:00
-- url     : https://prove2.me/submissions/4b2948d2-808d-4e02-8661-e736907376b9

import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
import Definitions.hex_50.hex_60.Def_Development_EtaleCohomology_TateTwists_MuTwistQuotientEmbedsInUnitTorsorPresheaf
import Theorems.hex_46.hex_59.Thm_LateralTheory_EtaleFoundations_KTP_sec_nat
import Theorems.hex_be.hex_59.Thm_LateralTheory_EtaleFoundations_KTP_sec_rel
import Theorems.hex_e8.hex_8d.Thm_LateralTheory_EtaleFoundations_KTP_iota_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.KTP
variable {q : ℕ} {A : Type} [CommRing A] {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M]
namespace LateralTheory.EtaleFoundations.KTP
theorem _root_.solution : MuTwistQuotientEmbedsInUnitTorsorPresheaf := by
  intro q _ T τ hl
  exact ⟨Gf q T τ, iota q T τ, iota_inj q T τ hl, sec q T τ, sec_nat q T τ, sec_rel q T τ⟩
end LateralTheory.EtaleFoundations.KTP
