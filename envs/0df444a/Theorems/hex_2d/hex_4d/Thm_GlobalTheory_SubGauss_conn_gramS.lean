-- Prove2me | Theorems.hex_2d.hex_4d.Thm_GlobalTheory_SubGauss_conn_gramS
-- name    : GlobalTheory.SubGauss.conn_gramS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:54.247327+00:00
-- url     : https://prove2.me/theorems/2d4d9129-900f-5e35-b17b-24e4fa67af82
-- title:
--   Sub Gauss: conn gram S
-- statement:
--   The Sub Gauss construction uses the conn gram S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleCurvatureFormula.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleCurvatureFormula.lean#L32-L39

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_40.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubGauss
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

theorem GlobalTheory.SubGauss.conn_gramS {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {x : V} (hu : IsUnit (H x).det)
    (hs : IsUnit (subGram (H x)).det) (ξ : V) :
    conn (gramS H) x ξ = orthProj (H x) * (conn H x ξ * incl m l) := by sorry
