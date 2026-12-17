-- Prove2me | Theorems.hex_26.hex_e3.Thm_P2M_GlobalTheory_ConstLat_EigenMinor_supN_smul__8e2f6908815d
-- name    : P2M_GlobalTheory_ConstLat_EigenMinor_supN_smul__8e2f6908815d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:27:32.952688+00:00
-- url     : https://prove2.me/theorems/26e31d4d-fa79-58e3-b92c-da1d1649828d
-- title:
--   P2 M Global Theory Const Lat Eigen Minor sup N smul  8e2f6908815d: P2 M Global Theory Const Lat Eigen Minor sup N smul  8e2f6908815d
-- statement:
--   The P2 M Global Theory Const Lat Eigen Minor sup N smul  8e2f6908815d construction uses the P2 M Global Theory Const Lat Eigen Minor sup N smul  8e2f6908815d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L22-L25

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem P2M_GlobalTheory_ConstLat_EigenMinor_supN_smul__8e2f6908815d {n : ℕ} (a : K) (x : Fin n → K) : supN w (a • x) = w a * supN w x := by sorry

alias «GlobalTheory».«ConstLat».«EigenMinor».«supN_smul'» := P2M_GlobalTheory_ConstLat_EigenMinor_supN_smul__8e2f6908815d
