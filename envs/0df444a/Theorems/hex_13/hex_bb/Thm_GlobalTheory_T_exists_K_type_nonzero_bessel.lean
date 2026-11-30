-- Prove2me | Theorems.hex_13.hex_bb.Thm_GlobalTheory_T_exists_K_type_nonzero_bessel
-- name    : GlobalTheory.T.exists_K_type_nonzero_bessel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:22:36.12215+00:00
-- url     : https://prove2.me/theorems/13bb9525-40c8-5390-9deb-29d609dc9fbf
-- title:
--   T: exists K type nonzero bessel
-- statement:
--   The T construction uses the exists K type nonzero bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsKTypeNonzeroBesselStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsKTypeNonzeroBesselStatement.lean#L8-L9

import Mathlib
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsKTypeNonzeroBessel
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_30.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsKTypeNonzeroBesselStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_K_type_nonzero_bessel : Hyps → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (l : R.H → Wp), R.IsDS ε mu → IsBes R z π l → NzOn R l → ∃ v ∈ R.TK, l v ≠ 0 := by sorry
