-- Prove2me | Theorems.hex_1d.hex_cb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_gens_subset_thGen
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.gens_subset_thGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:47:50.713127+00:00
-- url     : https://prove2.me/theorems/1dcb5c8d-5b7f-5a9b-a2cf-46500dcf5e02
-- title:
--   Bar Torsion Generators: gens subset th Gen
-- statement:
--   The Bar Torsion Generators construction uses the gens subset th Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L32-L35

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.gens_subset_thGen (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c) (α : 𝓞 E)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : gens Xo c nab α a n ⊆ thGen Xo c nab a n := by sorry
