-- Prove2me | Theorems.hex_06.hex_7f.Thm_UpperTheory_V_W_residualDatum_inertia_characters_trivial
-- name    : UpperTheory.V.W.residualDatum_inertia_characters_trivial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:03.556603+00:00
-- url     : https://prove2.me/theorems/067fd7b8-fb4c-4b1c-a501-c69573428dfb
-- title:
--   W: residual Datum inertia characters trivial
-- statement:
--   The W construction uses the residual Datum inertia characters trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ResidualDatumInertiaCharactersTrivial.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ResidualDatumInertiaCharactersTrivial.lean#L24-L36

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ResidualDatumInertiaCharactersTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W

theorem UpperTheory.V.W.residualDatum_inertia_characters_trivial :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [CharP (ResidueField O) l] (n : ℕ) (r : Resid F O n) (v : F.Vl) (i : Fin n) (g : F.mu v), r.psib v i g = 1 ∧ Units.map (residue O : O →* ResidueField O) (r.th v i g) = 1 := by sorry
