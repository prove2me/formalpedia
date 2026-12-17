-- Prove2me | Theorems.hex_28.hex_2f.Thm_GlobalTheory_TestChange_compl_le
-- name    : GlobalTheory.TestChange.compl_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:51:08.113046+00:00
-- url     : https://prove2.me/theorems/282fece1-effb-54e5-b4e3-37f343797cf5
-- title:
--   Test Change: compl le
-- statement:
--   The Test Change construction uses the compl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverChartLatticeTransformInverse.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverChartLatticeTransformInverse.lean#L107-L114

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_4a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TestChange

theorem GlobalTheory.TestChange.compl_le {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w) {g : ℕ}
    {U : Matrix (Fin (g + g)) (Fin g) K} {L : Matrix (Fin g) (Fin (g + g)) K} {Ji : Matrix (Fin (g + g)) (Fin (g + g)) K}
    (hU : ∀ i j, w (U i j) ≤ 1) (hL : ∀ i j, w (L i j) ≤ 1) (hJ : ∀ i j, w (Ji i j) ≤ 1) (i k : Fin (g + g)) :
    w (compl U L Ji i k) ≤ 1 := by sorry
