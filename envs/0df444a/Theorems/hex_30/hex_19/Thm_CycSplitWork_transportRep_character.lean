-- Prove2me | Theorems.hex_30.hex_19.Thm_CycSplitWork_transportRep_character
-- name    : CycSplitWork.transportRep_character
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:07:56.225804+00:00
-- url     : https://prove2.me/theorems/3019ab1d-3159-485f-a2b6-ca74f8edaa04
-- title:
--   Cyc Split Work: transport Rep character
-- statement:
--   The Cyc Split Work construction uses the transport Rep character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L19-L23

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]

theorem CycSplitWork.transportRep_character {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V] {n : ℕ}
    (e : V ≃ₗ[L] (Fin n → L)) (σ : Representation L G V) (g : G) :
    (transportRep e σ).character g = σ.character g := by sorry
