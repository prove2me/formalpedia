-- Prove2me | Theorems.hex_02.hex_ab.Thm_DiscreteGroups_sglob_DzFe_phi_inj
-- name    : DiscreteGroups.sglob.DzFe.phi_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:34.964424+00:00
-- url     : https://prove2.me/theorems/02abeeb5-155d-52c6-a80b-ec164d3aa28c
-- title:
--   Dz Fe: phi inj
-- statement:
--   The Dz Fe construction uses the phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/IsRowFixConj.lean#L60-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/IsRowFixConj.lean#L60-L88

import Mathlib
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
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

theorem DiscreteGroups.sglob.DzFe.phi_inj {j : ℕ} {p q : (SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)} (h : phi j p = phi j q) :
    p = q := by sorry
