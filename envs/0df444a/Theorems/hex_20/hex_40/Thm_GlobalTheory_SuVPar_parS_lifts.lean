-- Prove2me | Theorems.hex_20.hex_40.Thm_GlobalTheory_SuVPar_parS_lifts
-- name    : GlobalTheory.SuVPar.parS_lifts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:11:49.223533+00:00
-- url     : https://prove2.me/theorems/204014bb-e46d-5973-b1eb-11cad492aeae
-- title:
--   Su VPar: par S lifts
-- statement:
--   The Su VPar construction uses the par S lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L132-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L132-L149

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_8b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SuVPar

theorem GlobalTheory.SuVPar.parS_lifts : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Ext ε m π' π → ∀ lam' : Fin n → ℝ, IsParS lam' → (∃ S : Submodule ℂ H, IsKTypeS ε lam' π' (lowCh ε lam') S) → IsParU (fun a => lam' a + (m : ℝ) / n) ∧ ∑ a, (lam' a + (m : ℝ) / n) = (m : ℝ) := by sorry
