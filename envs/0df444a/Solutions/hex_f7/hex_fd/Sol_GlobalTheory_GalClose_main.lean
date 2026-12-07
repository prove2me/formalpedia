-- Prove2me | solution 1 for GlobalTheory.GalClose.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:50.960962+00:00
-- url     : https://prove2.me/submissions/a3f64415-c2e2-4f1c-b853-b01cf6a12c60

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GalRepRankTwo
import Definitions.hex_0a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGaloisCharacterOfAlgebraicStatement
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm7OfAutomorphicCsdTemperedPurity
import Definitions.hex_b3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitary
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_bf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfHyp
import Theorems.hex_d3.hex_72.Thm_GlobalTheory_GalClose_purity
import Theorems.hex_d2.hex_a0.Thm_GlobalTheory_GalClose_rankOne
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_GalFirstClause_galRep_rankTwo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_73.hex_40.Thm_GlobalTheory_T_exists_galois_character_of_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.GalClose
open GlobalTheory.CuspRep
namespace GlobalTheory.GalClose
theorem _root_.solution : GlobalTheory.NRows.Hypotheses₂ → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), Formalism.MainNotions.SumRepresentations.adm2 D := by
  intro hPr hL D P i
  refine ⟨fun a ha π hc hr => ?_, fun a π hr => purity hPr.clo hL D P a π hr, fun χ s hs => ?_⟩
  · rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · obtain rfl : a = 1 := by omega
      exact rankOne hPr hL D P i π hr
    · exact GlobalTheory.GalFirstClause.galRep_rankTwo hPr.fin hPr.gal hPr.car hPr.clo hL D P i a ha2 π hc hr
  · exact GlobalTheory.T.exists_galois_character_of_algebraic hPr.fin hPr.art hPr.chA hPr.chP hL D P i χ s hs
end GlobalTheory.GalClose
