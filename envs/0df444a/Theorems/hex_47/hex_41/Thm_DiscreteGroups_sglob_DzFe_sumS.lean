-- Prove2me | Theorems.hex_47.hex_41.Thm_DiscreteGroups_sglob_DzFe_sumS
-- name    : DiscreteGroups.sglob.DzFe.sumS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:29.051016+00:00
-- url     : https://prove2.me/theorems/4741625a-9365-556e-982b-2e08c6029029
-- title:
--   Dz Fe: sum S
-- statement:
--   The Dz Fe construction uses the sum S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L140-L143

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.sumS {β : Type} [AddCommMonoid β] (F : SIdx m → β) :
    ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), (if h : i < k then F ⟨(i, k), h⟩ else 0) = ∑ p : SIdx m, F p := by sorry
