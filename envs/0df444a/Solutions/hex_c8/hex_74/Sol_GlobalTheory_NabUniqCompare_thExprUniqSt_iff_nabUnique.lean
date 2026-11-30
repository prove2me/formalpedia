-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.thExprUniqSt_iff_nabUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:53:13.698918+00:00
-- url     : https://prove2.me/submissions/1d99586f-db11-4a99-bf1a-4fc521c3114d

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Theorems.hex_8c.hex_38.Thm_GlobalTheory_NabUniqCompare_thExprUniqSt_iff_top
import Theorems.hex_3e.hex_ae.Thm_GlobalTheory_NabUniqCompare_uniqueOn_top_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ThExprUniqSt ↔
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l), NabUnique Xo c :=
  thExprUniqSt_iff_top.trans (forall₅_congr fun _ _ _ _ _ => forall₄_congr fun _ _ Xo c => uniqueOn_top_iff Xo c)
end GlobalTheory.NabUniqCompare
