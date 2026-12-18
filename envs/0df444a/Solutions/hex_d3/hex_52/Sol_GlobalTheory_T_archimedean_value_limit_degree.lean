-- Prove2me | solution 1 for GlobalTheory.T.archimedean_value_limit_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T07:20:09.569948+00:00
-- url     : https://prove2.me/submissions/ae8bed9c-b5a7-49eb-b810-06da5ccbeb6d

import Mathlib
import Definitions.hex_e5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegree
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegreeStatement
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_val
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_SurfLimit_tendsto_val
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_ZH_PsiForm_tendsto_val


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
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → ∀ r : ℝ, Ch2Const r → OnObj fun _ O _ _ _ _ => ∀ c (M : DRBase O c) (I : M.Emb) (z : M.B), I.Good z 0 → CharZero (M.B.residueField z) → Tendsto (fun R => M.val R z 0) atTop (𝓝 (r * (M.deg z 1 : ℝ))) := by
  first | exact @GlobalTheory.SurfLimit.tendsto_val | exact GlobalTheory.SurfLimit.tendsto_val | (intros; apply GlobalTheory.SurfLimit.tendsto_val <;> assumption)
end _root_.GlobalTheory.T
