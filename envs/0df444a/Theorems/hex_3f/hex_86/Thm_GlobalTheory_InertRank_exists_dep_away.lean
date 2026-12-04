-- Prove2me | Theorems.hex_3f.hex_86.Thm_GlobalTheory_InertRank_exists_dep_away
-- name    : GlobalTheory.InertRank.exists_dep_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:54:32.425957+00:00
-- url     : https://prove2.me/theorems/3f867dc0-90c8-55cf-aec5-e45e5a4c0aa4
-- title:
--   Inert Rank: exists dep away
-- statement:
--   The Inert Rank construction uses the exists dep away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdAllAway.lean#L61-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdAllAway.lean#L61-L93

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.InertRank

theorem GlobalTheory.InertRank.exists_dep_away {E : Type} [Field E] [NumberField E] {n : ℕ} {ι : Type} [Fintype ι]
    (P : HeightOneSpectrum (𝓞 E)) (v : ι → Fin n → E) (hcard : n < Fintype.card ι) :
    ∃ b : ι → 𝓞 E, ∑ i, b i • v i = 0 ∧ ∃ j, b j ∉ P.asIdeal := by sorry
