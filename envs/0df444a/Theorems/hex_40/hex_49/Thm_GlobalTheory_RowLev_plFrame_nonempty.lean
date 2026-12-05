-- Prove2me | Theorems.hex_40.hex_49.Thm_GlobalTheory_RowLev_plFrame_nonempty
-- name    : GlobalTheory.RowLev.plFrame_nonempty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:28:11.69211+00:00
-- url     : https://prove2.me/theorems/404935f1-1086-53f2-9c07-832e7a742362
-- title:
--   Row Lev: pl Frame nonempty
-- statement:
--   The Row Lev construction uses the pl Frame nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAddEquivOfCard.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAddEquivOfCard.lean#L48-L59

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev

theorem GlobalTheory.RowLev.plFrame_nonempty : ∀ (I : AutInst) (N p : ℕ) (w : HeightOneSpectrum (𝓞 I.E)), I.n = N → p.Prime → Ideal.absNorm w.asIdeal = p → Nonempty (PlFrame I N p w) ∧ ∀ (fr : PlFrame I N p w) (y : I.Lf), fr.c y = 0 ↔ (y : Fin I.n → (I.E ⊗[I.F] Af I.F)) ∈ extId I w.asIdeal • I.Lf := by sorry
