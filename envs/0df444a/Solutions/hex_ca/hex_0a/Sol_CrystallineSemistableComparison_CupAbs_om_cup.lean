-- Prove2me | solution 1 for CrystallineSemistableComparison.CupAbs.om_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:03.122503+00:00
-- url     : https://prove2.me/submissions/18204728-c027-45f3-98c1-5be872e2973a

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Theorems.hex_67.hex_06.Thm_CrystallineSemistableComparison_P_cup_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
variable {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R} (m : GlobalTheory.LogCris.Mor L L' σ) {Λ Λ' : Type}
  [CommRing Λ] [CommRing Λ'] {c : Λ →+* b.R} {c' : Λ' →+* b'.R} (σ₀ : Λ →+* Λ') (h : ∀ a, σ (c a) = c' (σ₀ a))
namespace CrystallineSemistableComparison.CupAbs
theorem _root_.solution {p q n : ℕ} (e : p + q = n) (x : CH.H (B.OM L c) p) (y : CH.H (B.OM L c) q) :
    (B.omMor m σ₀ h).pull n ((CH.mulP (B.OA L c)).cup e x y) =
      (CH.mulP (B.OA L' c')).cup e ((B.omMor m σ₀ h).pull p x) ((B.omMor m σ₀ h).pull q y) :=
  P.cup_pull (CH.mulP (B.OA L c)) (CH.mulP (B.OA L' c')) (B.omMor m σ₀ h).G (B.omMor m σ₀ h).τ (B.omMor m σ₀ h).τ
    (B.omMor m σ₀ h).τ (B.omMor m σ₀ h).nat (B.omMor m σ₀ h).nat (B.omMor m σ₀ h).nat (fun _ _ _ => rfl) e x y
end CrystallineSemistableComparison.CupAbs
