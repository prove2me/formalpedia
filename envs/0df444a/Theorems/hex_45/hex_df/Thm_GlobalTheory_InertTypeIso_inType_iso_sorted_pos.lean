-- Prove2me | Theorems.hex_45.hex_df.Thm_GlobalTheory_InertTypeIso_inType_iso_sorted_pos
-- name    : GlobalTheory.InertTypeIso.inType_iso_sorted_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:51.40486+00:00
-- url     : https://prove2.me/theorems/45dff0eb-c1da-5583-bb6b-b2164674b657
-- title:
--   Inert Type Iso: in Type iso sorted pos
-- statement:
--   The Inert Type Iso construction uses the in Type iso sorted pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean#L76-L85

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open GlobalTheory GlobalTheory.InertTypeIso
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : Ideal (𝓞 E))

theorem GlobalTheory.InertTypeIso.inType_iso_sorted_pos : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (P : Ideal (𝓞 E)) (s : List ℕ),
    ∃ y : List ℕ, y.Pairwise (· ≥ ·) ∧ (∀ a ∈ y, 0 < a) ∧ Nonempty (inType P s ≃ₗ[𝓞 E] inType P y) := by sorry
