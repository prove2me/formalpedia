-- Prove2me | Theorems.hex_36.hex_df.Thm_GlobalTheory_RecGaps_bigEnt
-- name    : GlobalTheory.RecGaps.bigEnt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:19:43.531049+00:00
-- url     : https://prove2.me/theorems/36dfcaa4-3121-548a-8613-b2262fa98a3f
-- title:
--   Rec Gaps: big Ent
-- statement:
--   The Rec Gaps construction uses the big Ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnchoredWeightIndefiniteLiftGaps.lean#L94-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnchoredWeightIndefiniteLiftGaps.lean#L94-L128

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
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem GlobalTheory.RecGaps.bigEnt (p : PtAt ex Csz) (P : ParameterChoice' D L) (i : Fin D.R.m) (t : D.what₂.Tau) (j : ℕ)
    (hj : j < (D.R.sigW ((i : ℕ) + 1)).1) :
    ((wtA (p.κ i) (DV.tauEmb D t, j) : ℕ) : ℤ) =
      ⌊lamAt (D.hc t) j + (D.hc t).e i - (((D.R.sigW ((i : ℕ) + 1)).1 : ℚ) - (j + 1)) - ((D.R.t : ℚ) + 1) / 2⌋ ∧
    0 ≤ ⌊lamAt (D.hc t) j + (D.hc t).e i - (((D.R.sigW ((i : ℕ) + 1)).1 : ℚ) - (j + 1)) - ((D.R.t : ℚ) + 1) / 2⌋ := by sorry
