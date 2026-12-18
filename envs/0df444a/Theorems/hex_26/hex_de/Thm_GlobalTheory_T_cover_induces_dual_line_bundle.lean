-- Prove2me | Theorems.hex_26.hex_de.Thm_GlobalTheory_T_cover_induces_dual_line_bundle
-- name    : GlobalTheory.T.cover_induces_dual_line_bundle
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:53:06.585809+00:00
-- url     : https://prove2.me/theorems/26de6509-ffe6-580b-97af-39e2e9ed74a7
-- title:
--   T: cover induces dual line bundle
-- statement:
--   The T construction uses the cover induces dual line bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverInducesDualLineBundleStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverInducesDualLineBundleStatement.lean#L13-L14

import Mathlib
import Definitions.hex_4d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverInducesDualLineBundle
import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverInducesDualLineBundleStatement
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_00.hex_98.Thm_GlobalTheory_Mean4O_ReadsProj_HalfWeight_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TwoLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cover_induces_dual_line_bundle : ∀ (D : D7) (O : Setup D), O.Core → ∀ (R : ℝ) (c : O.s.Comp) (V : Cover (O.var c)) (st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ) (L : HermLB V.p), V.Induces (lineAdl O R c st 1) L 1 → V.Induces (lineAdl O R c st (-1)) L.dual 1 := by sorry
