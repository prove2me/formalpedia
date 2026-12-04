-- Prove2me | Theorems.hex_06.hex_dc.Thm_GlobalTheory_RallisMeas_secondCountable_WO
-- name    : GlobalTheory.RallisMeas.secondCountable_WO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:39:34.564948+00:00
-- url     : https://prove2.me/theorems/06dc7c95-d1ac-5579-94e7-7d7b20d8b9c0
-- title:
--   Rallis Meas: second Countable WO
-- statement:
--   The Rallis Meas construction uses the second Countable WO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilLagrangianTermStronglyMeasurable.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilLagrangianTermStronglyMeasurable.lean#L23-L24

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_1e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermStronglyMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open scoped GlobalTheory.GaugeEx
open GlobalTheory GlobalTheory.RallisMeas
variable {D : D7}

theorem GlobalTheory.RallisMeas.secondCountable_WO (V W : HSp D) : SecondCountableTopology (WO V W) := by sorry
