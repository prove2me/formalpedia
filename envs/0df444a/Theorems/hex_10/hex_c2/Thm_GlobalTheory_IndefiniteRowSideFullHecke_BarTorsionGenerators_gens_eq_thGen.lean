-- Prove2me | Theorems.hex_10.hex_c2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_gens_eq_thGen
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.gens_eq_thGen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:29.476995+00:00
-- url     : https://prove2.me/theorems/10c2a7c0-2a4c-5ef9-8bc2-0e7ac1de9232
-- title:
--   Bar Torsion Generators: gens eq th Gen
-- statement:
--   The Bar Torsion Generators construction uses the gens eq th Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L37-L43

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.gens_eq_thGen (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c) {α : 𝓞 E}
    (hα : l.Mb = Ideal.span {H.bar α}) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    gens Xo c nab α a n = thGen Xo c nab a n := by sorry
