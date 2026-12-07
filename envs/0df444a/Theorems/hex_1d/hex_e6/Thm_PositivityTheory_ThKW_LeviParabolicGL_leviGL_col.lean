-- Prove2me | Theorems.hex_1d.hex_e6.Thm_PositivityTheory_ThKW_LeviParabolicGL_leviGL_col
-- name    : PositivityTheory.ThKW.LeviParabolicGL.leviGL_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:08.800515+00:00
-- url     : https://prove2.me/theorems/1de673bc-1a5e-51b6-88dc-31146ac82889
-- title:
--   Levi Parabolic GL: levi GL col
-- statement:
--   The Levi Parabolic GL construction uses the levi GL col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L184-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L184-L191

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LeviParabolicGL
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

theorem PositivityTheory.ThKW.LeviParabolicGL.leviGL_col (c : R →+* R) {r : R} (hr : 2 * r = 1) {J : Matrix (Fin n) (Fin n) R} (hJu : IsUnit J.det)
    (t : GL (Fin n) R) :
    ((leviGL c hr hJu t : GL (Fin (n + n)) R) : Matrix (Fin (n + n)) (Fin (n + n)) R) *
        PositivityTheory.ThKW.ModulusFactorDefinition.dC R n = PositivityTheory.ThKW.ModulusFactorDefinition.dC R n * t.1 := by sorry
