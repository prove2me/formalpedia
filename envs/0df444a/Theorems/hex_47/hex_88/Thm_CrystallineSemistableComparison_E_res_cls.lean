-- Prove2me | Theorems.hex_47.hex_88.Thm_CrystallineSemistableComparison_E_res_cls
-- name    : CrystallineSemistableComparison.E.res_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:39:00.292152+00:00
-- url     : https://prove2.me/theorems/4788c86b-dafc-5976-a78c-e490440985d0
-- title:
--   E: res cls
-- statement:
--   The E construction uses the res cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L56-L60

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

theorem CrystallineSemistableComparison.E.res_cls (h6 : FRes) (E : EtIn) (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (G : C ⥤ El M.P) (n : ℕ)
    (x : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 1) (v : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 0)
    (hv : eM hN H r M n 0 2 v = eM hN H r M n 1 2 x) (y : CH.H (G ⋙ modF (AcrEl M.P n)) 2) (he : eG hN H r M G n 1 2 x = y) :
    (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 (eM hN H r M n 0 2 v) = y := by sorry
