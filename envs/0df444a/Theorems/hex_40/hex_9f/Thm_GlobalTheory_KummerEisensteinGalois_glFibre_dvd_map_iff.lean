-- Prove2me | Theorems.hex_40.hex_9f.Thm_GlobalTheory_KummerEisensteinGalois_glFibre_dvd_map_iff
-- name    : GlobalTheory.KummerEisensteinGalois.glFibre_dvd_map_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:36.188711+00:00
-- url     : https://prove2.me/theorems/409f69ec-fd36-46a5-9805-8afcdad61946
-- title:
--   Kummer Eisenstein Galois: gl Fibre dvd map iff
-- statement:
--   The Kummer Eisenstein Galois construction uses the gl Fibre dvd map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumGl2FirstColumnUnitSetSuccFibre.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumGl2FirstColumnUnitSetSuccFibre.lean#L22-L24

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois

theorem GlobalTheory.KummerEisensteinGalois.glFibre_dvd_map_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (x : ZMod (p ^ (n + 1))) :
    p ∣ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x).val ↔ p ∣ x.val := by sorry
