-- Prove2me | Theorems.hex_04.hex_fa.Thm_GlobalTheory_WholeFlag_GlueProof_TestPt_gram_eq_dot
-- name    : GlobalTheory.WholeFlag.GlueProof.TestPt.gram_eq_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:31:42.626888+00:00
-- url     : https://prove2.me/theorems/04fa6517-64a5-5298-a640-9332875bcaac
-- title:
--   Test Pt: gram eq dot
-- statement:
--   The Test Pt construction uses the gram eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartSectionDivisor.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartSectionDivisor.lean#L37-L42

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameGram
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_cb.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisor
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof GlobalTheory.WholeFlag.GlueProof.TestPt

theorem GlobalTheory.WholeFlag.GlueProof.TestPt.gram_eq_dot {K : Type} [CommRing K] {n g : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin n) (Fin g) K) (B : Matrix (Fin g) (Fin g) K) (i k : Fin g) :
    ((H * B).transpose * J * (H * B)) i k =
      dotProduct (H *ᵥ fun l => B l i) (J *ᵥ (H *ᵥ fun l => B l k)) := by sorry
