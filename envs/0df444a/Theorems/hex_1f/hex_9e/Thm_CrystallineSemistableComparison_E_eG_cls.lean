-- Prove2me | Theorems.hex_1f.hex_9e.Thm_CrystallineSemistableComparison_E_eG_cls
-- name    : CrystallineSemistableComparison.E.eG_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:52.849926+00:00
-- url     : https://prove2.me/theorems/1f9edeed-89f9-5619-bf53-9062074341a3
-- title:
--   E: e G cls
-- statement:
--   The E construction uses the e G cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L41-L47

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]

theorem CrystallineSemistableComparison.E.eG_cls (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (G : C ⥤ El M.P) (n : ℕ)
    (x : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 1) (z : Cn (probe H r (G ⋙ CategoryOfElements.π _) n).L 2)
    (hz : d (probe H r (G ⋙ CategoryOfElements.π _) n).L 2 z = 0)
    (he : (pts H r M G n).et 1 2 x = (cx (probe H r (G ⋙ CategoryOfElements.π _) n).L).cls z hz) :
    ∃ hz' : d (G ⋙ modF (AcrEl M.P n)) 2 (lcCo hN H r G n 2 z) = 0,
      eG hN H r M G n 1 2 x = (cx (G ⋙ modF (AcrEl M.P n))).cls (lcCo hN H r G n 2 z) hz' := by sorry
