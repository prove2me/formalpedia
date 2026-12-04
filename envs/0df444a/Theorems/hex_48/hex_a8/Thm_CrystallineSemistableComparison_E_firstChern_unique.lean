-- Prove2me | Theorems.hex_48.hex_a8.Thm_CrystallineSemistableComparison_E_firstChern_unique
-- name    : CrystallineSemistableComparison.E.firstChern_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:13:16.40548+00:00
-- url     : https://prove2.me/theorems/48a81a6b-7941-5510-b10e-7b04b3e50640
-- title:
--   E: first Chern unique
-- statement:
--   The E construction uses the first Chern unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernUnique.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernUnique.lean#L13-L15

import Mathlib
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_ef.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_Inputs
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Theorems.hex_2e.hex_a1.Thm_CrystallineSemistableComparison_E_Main_firstChern_unique
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.E

theorem CrystallineSemistableComparison.E.firstChern_unique (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] (X : Scheme.{0}) (q : X ⟶ Spec (CommRingCat.of O))
    (κ : O →+* OC l) (D : LineData X) (h : Etale D.f) (y y' : ∀ n, MH (PX q κ) n 2) :
    IsFirstChernClassOfLineBundle q κ D y → IsFirstChernClassOfLineBundle q κ D y' → y = y' := by sorry
