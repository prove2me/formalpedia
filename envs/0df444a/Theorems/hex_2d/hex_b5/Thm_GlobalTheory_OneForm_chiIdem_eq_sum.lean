-- Prove2me | Theorems.hex_2d.hex_b5.Thm_GlobalTheory_OneForm_chiIdem_eq_sum
-- name    : GlobalTheory.OneForm.chiIdem_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:07.820727+00:00
-- url     : https://prove2.me/theorems/2db5fa2e-2cd9-50f6-bcd1-47bb45f9418c
-- title:
--   One Form: chi Idem eq sum
-- statement:
--   The One Form construction uses the chi Idem eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L79-L99

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.OneForm.chiIdem_eq_sum {χ : G → K} (h : IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (hne : typeSum P ψ χ ≠ 0) :
    ∃ c : K, chiIdem χ =
      c • ∑ g : G, MonoidAlgebra.single g (1 : K) * (lvlIdem P ψ * (MonoidAlgebra.single g⁻¹ (1 : K) * chiIdem χ)) := by sorry
