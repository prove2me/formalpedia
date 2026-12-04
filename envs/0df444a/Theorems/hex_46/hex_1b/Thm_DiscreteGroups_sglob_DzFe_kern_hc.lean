-- Prove2me | Theorems.hex_46.hex_1b.Thm_DiscreteGroups_sglob_DzFe_kern_hc
-- name    : DiscreteGroups.sglob.DzFe.kern_hc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:00:52.272477+00:00
-- url     : https://prove2.me/theorems/461b0951-a009-5ef4-a709-5ebb5b1bfb9d
-- title:
--   Dz Fe: kern hc
-- statement:
--   The Dz Fe construction uses the kern hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L216-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L216-L224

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

theorem DiscreteGroups.sglob.DzFe.kern_hc (y : Mt g (m + 1)) :
    ((fun p : SIdx m => y p.1.2 p.1.1 - if (p.1.2 : ℕ) = p.1.1 + 1 then (1 : ZMod g) else 0) = 0) ↔
      ∀ i k : Fin (m + 1), i < k → y k i = if (k : ℕ) = i + 1 then 1 else 0 := by sorry
