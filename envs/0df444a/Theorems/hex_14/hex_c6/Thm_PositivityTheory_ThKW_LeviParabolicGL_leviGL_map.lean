-- Prove2me | Theorems.hex_14.hex_c6.Thm_PositivityTheory_ThKW_LeviParabolicGL_leviGL_map
-- name    : PositivityTheory.ThKW.LeviParabolicGL.leviGL_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:16.054959+00:00
-- url     : https://prove2.me/theorems/14c68642-5803-5b71-986b-982d4f049410
-- title:
--   Levi Parabolic GL: levi GL map
-- statement:
--   The Levi Parabolic GL construction uses the levi GL map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L193-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L193-L200

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem PositivityTheory.ThKW.LeviParabolicGL.leviGL_map {R' : Type} [CommRing R'] (φ : R →+* R') (c : R →+* R) (c' : R' →+* R')
    (hφ : ∀ x, φ (c x) = c' (φ x)) {r : R} (hr : 2 * r = 1) (hr' : 2 * φ r = 1)
    {J : Matrix (Fin n) (Fin n) R} (hJu : IsUnit J.det) (hJu' : IsUnit (J.map φ).det) (t : GL (Fin n) R) :
    Formalism.UG.bc φ (leviGL c hr hJu t) = leviGL c' hr' hJu' (Matrix.GeneralLinearGroup.map φ t) := by sorry
