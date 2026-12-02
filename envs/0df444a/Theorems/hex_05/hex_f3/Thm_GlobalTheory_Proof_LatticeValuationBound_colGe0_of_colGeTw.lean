-- Prove2me | Theorems.hex_05.hex_f3.Thm_GlobalTheory_Proof_LatticeValuationBound_colGe0_of_colGeTw
-- name    : GlobalTheory.Proof.LatticeValuationBound.colGe0_of_colGeTw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:42.500442+00:00
-- url     : https://prove2.me/theorems/05f3bd07-ad66-5e88-8a2b-679187ac87e5
-- title:
--   Lattice Valuation Bound: col Ge0 of col Ge Tw
-- statement:
--   The Lattice Valuation Bound construction uses the col Ge0 of col Ge Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeValuationBound.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeValuationBound.lean#L81-L87

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeValuationBound
variable {D : D7}

theorem GlobalTheory.Proof.LatticeValuationBound.colGe0_of_colGeTw (T : TwForms D) (h0 : StepZeroRef D) {u : D.what₂.Word} {w : D.what₂.places.Pl}
    {x : ((D.fm u).lat 0).V} {s : ℝ} (h : ColGeTw T u D.what₂.mu0 w x s) : ColGe0 D u w x s := by sorry
