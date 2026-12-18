-- Prove2me | solution 1 for GlobalTheory.T.height_degree_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:11:27.620534+00:00
-- url     : https://prove2.me/submissions/59911cf9-bf85-4ba5-a5e8-9fb9a464a3b9

import Mathlib
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPublished
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPrintsStatement
import Theorems.hex_67.hex_74.Thm_GlobalTheory_DegreeOnObjects_tieDeg_onObj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ _ T _ _ => TieDeg T := by
  first | exact @GlobalTheory.DegreeOnObjects.tieDeg_onObj | exact GlobalTheory.DegreeOnObjects.tieDeg_onObj | (intros; apply GlobalTheory.DegreeOnObjects.tieDeg_onObj <;> assumption)
end _root_.GlobalTheory.T
