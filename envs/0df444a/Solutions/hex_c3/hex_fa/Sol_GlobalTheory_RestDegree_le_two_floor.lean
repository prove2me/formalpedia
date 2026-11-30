-- Prove2me | solution 1 for GlobalTheory.RestDegree.le_two_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:36.464314+00:00
-- url     : https://prove2.me/submissions/52c2c23f-1175-47e0-b8d3-0c80dbfcd425

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
open GlobalTheory GlobalTheory.RestDegree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (j : ℕ)
namespace GlobalTheory.RestDegree
theorem _root_.solution {x : ℝ} (h : 1 ≤ x) : 1 ≤ (⌊x⌋₊ : ℝ) ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h)
  have h2 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have h3 := Nat.lt_floor_add_one x
  exact ⟨h2, by linarith⟩
end GlobalTheory.RestDegree
