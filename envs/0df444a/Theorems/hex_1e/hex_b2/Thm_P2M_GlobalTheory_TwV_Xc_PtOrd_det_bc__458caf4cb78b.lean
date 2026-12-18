-- Prove2me | Theorems.hex_1e.hex_b2.Thm_P2M_GlobalTheory_TwV_Xc_PtOrd_det_bc__458caf4cb78b
-- name    : P2M_GlobalTheory_TwV_Xc_PtOrd_det_bc__458caf4cb78b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:25:29.548712+00:00
-- url     : https://prove2.me/theorems/1eb2627b-20b2-5954-a2b8-4e839f7e9aab
-- title:
--   P2 M Global Theory Tw V Xc Pt Ord det bc  458caf4cb78b: P2 M Global Theory Tw V Xc Pt Ord det bc  458caf4cb78b
-- statement:
--   The P2 M Global Theory Tw V Xc Pt Ord det bc  458caf4cb78b construction uses the P2 M Global Theory Tw V Xc Pt Ord det bc  458caf4cb78b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePointDetNormOneOrderEqNegLength.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePointDetNormOneOrderEqNegLength.lean#L16-L19

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_85.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepChartsPlacesFirstFactorEqStepZeroStatement
import Definitions.hex_cb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.PtOrd

theorem P2M_GlobalTheory_TwV_Xc_PtOrd_det_bc__458caf4cb78b {A B : Type} [CommRing A] [CommRing B] {m : Type} [Fintype m] [DecidableEq m] (φ : A →+* B) (x : GL m A) :
    ((Matrix.GeneralLinearGroup.det (Formalism.UG.bc φ x) : Bˣ) : B) = φ ((Matrix.GeneralLinearGroup.det x : Aˣ) : A) := by sorry

alias «GlobalTheory».«TwV».«Xc».«PtOrd».«det_bc'» := P2M_GlobalTheory_TwV_Xc_PtOrd_det_bc__458caf4cb78b
