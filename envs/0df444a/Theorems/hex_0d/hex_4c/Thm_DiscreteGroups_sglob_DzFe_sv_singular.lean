-- Prove2me | Theorems.hex_0d.hex_4c.Thm_DiscreteGroups_sglob_DzFe_sv_singular
-- name    : DiscreteGroups.sglob.DzFe.sv_singular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:36:02.646257+00:00
-- url     : https://prove2.me/theorems/0d4c6fa9-b1e0-519b-96d3-b4a27d94d6de
-- title:
--   Dz Fe: sv singular
-- statement:
--   The Dz Fe construction uses the sv singular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L143-L156

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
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
open GlobalTheory.GLq Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.sv_singular (hτ : IsCusp τ.character) (hm : 0 < m) (u : Gn g (m + 1)) (b : Fin (m + 1) → ZMod g)
    (hb : b 0 = 0) (v : τ) : sv ψ₀ τ ((u : Mt g (m + 1)) * Hm b) v = 0 := by sorry
