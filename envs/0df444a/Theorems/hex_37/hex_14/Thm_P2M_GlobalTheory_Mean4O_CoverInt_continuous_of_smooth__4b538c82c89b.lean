-- Prove2me | Theorems.hex_37.hex_14.Thm_P2M_GlobalTheory_Mean4O_CoverInt_continuous_of_smooth__4b538c82c89b
-- name    : P2M_GlobalTheory_Mean4O_CoverInt_continuous_of_smooth__4b538c82c89b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:40:27.567189+00:00
-- url     : https://prove2.me/theorems/37145366-f18c-5c04-9202-b091c69f685b
-- title:
--   P2 M Global Theory Mean4 O Cover Int continuous of smooth  4b538c82c89b: P2 M Global Theory Mean4 O Cover Int continuous of smooth  4b538c82c89b
-- statement:
--   The P2 M Global Theory Mean4 O Cover Int continuous of smooth  4b538c82c89b construction uses the P2 M Global Theory Mean4 O Cover Int continuous of smooth  4b538c82c89b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqDifferencePotentialMeasures.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqDifferencePotentialMeasures.lean#L26-L35

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}

theorem P2M_GlobalTheory_Mean4O_CoverInt_continuous_of_smooth__4b538c82c89b {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {f : X → ℝ}
    (hf : A.Smooth f) : Continuous f := by sorry

alias «GlobalTheory».«Mean4O».«CoverInt».«continuous_of_smooth'» := P2M_GlobalTheory_Mean4O_CoverInt_continuous_of_smooth__4b538c82c89b
