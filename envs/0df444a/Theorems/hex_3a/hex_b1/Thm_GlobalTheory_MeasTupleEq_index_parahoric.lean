-- Prove2me | Theorems.hex_3a.hex_b1.Thm_GlobalTheory_MeasTupleEq_index_parahoric
-- name    : GlobalTheory.MeasTupleEq.index_parahoric
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:53.933448+00:00
-- url     : https://prove2.me/theorems/3ab1bebc-5e03-5180-8413-2be0b1a8984f
-- title:
--   Meas Tuple Eq: index parahoric
-- statement:
--   The Meas Tuple Eq construction uses the index parahoric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MyTiedNotMeasTupleTied.lean#L34-L43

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

theorem GlobalTheory.MeasTupleEq.index_parahoric (O : Type) [CommRing O] [IsLocalRing O] (r d : ℕ) :
    (parahoric (IsLocalRing.maximalIdeal O) r d).index =
      (parahoric (⊥ : Ideal (IsLocalRing.ResidueField O)) r d).index := by sorry
