-- Prove2me | Theorems.hex_10.hex_bd.Thm_GlobalTheory_MeasTupleEq_localIndex_ne_one
-- name    : GlobalTheory.MeasTupleEq.localIndex_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:54.208192+00:00
-- url     : https://prove2.me/theorems/10bd6100-af78-5e14-a0a2-4fb77a9aa5b1
-- title:
--   Meas Tuple Eq: local Index ne one
-- statement:
--   The Meas Tuple Eq construction uses the local Index ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L114-L128

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq

theorem GlobalTheory.MeasTupleEq.localIndex_ne_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {r d : ℕ} (hr : 0 < r)
    (hd : 0 < d) : localIndex v r d ≠ 1 := by sorry
