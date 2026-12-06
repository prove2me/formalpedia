-- Prove2me | Theorems.hex_2a.hex_91.Thm_GlobalTheory_RawLift_countable_numberField_type
-- name    : GlobalTheory.RawLift.countable_numberField_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:08.709568+00:00
-- url     : https://prove2.me/theorems/2a91d944-2f30-5963-bdff-a8d4c8b774fb
-- title:
--   Raw Lift: countable number Field type
-- statement:
--   The Raw Lift construction uses the countable number Field type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CountableDoubledHermitianLagrangians.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CountableDoubledHermitianLagrangians.lean#L14-L16

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CountableDoubledHermitianLagrangians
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
open GlobalTheory GlobalTheory.RawLift

theorem GlobalTheory.RawLift.countable_numberField_type (K : Type) [Field K] [NumberField K] : Countable K := by sorry
