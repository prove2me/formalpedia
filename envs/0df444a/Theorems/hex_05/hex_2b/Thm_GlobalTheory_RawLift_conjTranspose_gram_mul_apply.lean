-- Prove2me | Theorems.hex_05.hex_2b.Thm_GlobalTheory_RawLift_conjTranspose_gram_mul_apply
-- name    : GlobalTheory.RawLift.conjTranspose_gram_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:46.182303+00:00
-- url     : https://prove2.me/theorems/052b03e4-5563-5c36-b390-24e4abbafe88
-- title:
--   Raw Lift: conj Transpose gram mul apply
-- statement:
--   The Raw Lift construction uses the conj Transpose gram mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsotropicFrameLagrangianFirstSummand.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsotropicFrameLagrangianFirstSummand.lean#L18-L23

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_99.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActEquivSymmApply
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsotropicFrameLagrangianFirstSummand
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
open GlobalTheory GlobalTheory.RawLift

theorem GlobalTheory.RawLift.conjTranspose_gram_mul_apply {D : D7} {n s t : ℕ} (G : Matrix (Fin n) (Fin n) D.host.E)
    (A : Matrix (Fin n) (Fin s) D.host.E) (B : Matrix (Fin n) (Fin t) D.host.E) (a : Fin s) (c : Fin t) :
    (Aᴴ * G * B) a c = star (fun k => A k a) ⬝ᵥ G.mulVec (fun k => B k c) := by sorry
