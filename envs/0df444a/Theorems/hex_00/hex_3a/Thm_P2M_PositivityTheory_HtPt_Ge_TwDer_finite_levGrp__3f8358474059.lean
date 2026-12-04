-- Prove2me | Theorems.hex_00.hex_3a.Thm_P2M_PositivityTheory_HtPt_Ge_TwDer_finite_levGrp__3f8358474059
-- name    : P2M_PositivityTheory_HtPt_Ge_TwDer_finite_levGrp__3f8358474059
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:34.981603+00:00
-- url     : https://prove2.me/theorems/003ac07f-7861-5b36-af6f-b39bae07c216
-- title:
--   P2 M Positivity Theory Ht Pt Ge Tw Der finite lev Grp  3f8358474059: P2 M Positivity Theory Ht Pt Ge Tw Der finite lev Grp  3f8358474059
-- statement:
--   The P2 M Positivity Theory Ht Pt Ge Tw Der finite lev Grp  3f8358474059 construction uses the P2 M Positivity Theory Ht Pt Ge Tw Der finite lev Grp  3f8358474059 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValuationRingOfIntegers.lean#L463-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValuationRingOfIntegers.lean#L463-L471

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_28.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeCanon
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_0d.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianAdicTorsionOneStatement
import Definitions.hex_ef.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumber
import Definitions.hex_8e.hex_5f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValuationRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge PositivityTheory.HtPt.Ge.TwDer
open GlobalTheory.CompanionTheory PositivityTheory.HtPt.Ge.Tan
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi

theorem P2M_PositivityTheory_HtPt_Ge_TwDer_finite_levGrp__3f8358474059 {La : Type} [AddCommGroup La] [Module.Finite ℤ La] {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Finite (LevGrp La p n) := by sorry

alias «PositivityTheory».«HtPt».«Ge».«TwDer».«finite_levGrp'» := P2M_PositivityTheory_HtPt_Ge_TwDer_finite_levGrp__3f8358474059
