-- Prove2me | solution 1 for GlobalTheory.RecGaps.two_nodeGap_add_six_le_roundingConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:19:25.516785+00:00
-- url     : https://prove2.me/submissions/cc78134c-505f-4d4b-a4cf-ce579937ca4f

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_50.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnchoredWeightIndefiniteLiftGaps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
  GlobalTheory.CompHS GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RecGaps
open Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.NTheta
variable {R : Ranks}
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D}
  {Kc : Formalism.MainNotions.G.Consts} {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ}
open GlobalTheory.BigTop Formalism.IndefR.Links
namespace GlobalTheory.RecGaps
theorem _root_.solution (P : ParameterChoice' D L) : 2 * (D.R.t : ℝ) + 6 ≤ LevelStarExponents.h0 L := by
  have h := P.h0_ge.2.2.2.2.1
  have : (0 : ℝ) ≤ 4 * (D.R.N D.R.m : ℝ) ^ 3 := by positivity
  linarith
end GlobalTheory.RecGaps
