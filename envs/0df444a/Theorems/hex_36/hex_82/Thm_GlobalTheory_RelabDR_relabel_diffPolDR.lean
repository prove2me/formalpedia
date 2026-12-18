-- Prove2me | Theorems.hex_36.hex_82.Thm_GlobalTheory_RelabDR_relabel_diffPolDR
-- name    : GlobalTheory.RelabDR.relabel_diffPolDR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:37:06.750718+00:00
-- url     : https://prove2.me/theorems/36822294-c258-561d-ba77-cdd70c6eb0ae
-- title:
--   Relab DR: relabel diff Pol DR
-- statement:
--   The Relab DR construction uses the relabel diff Pol DR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFamilySignsDimensionCount.lean#L94-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFamilySignsDimensionCount.lean#L94-L152

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
import Definitions.hex_95.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSignsStatement
import Definitions.hex_35.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabellingStatement
import Definitions.hex_6f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionLambdaStatement
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminantStatement
import Definitions.hex_ab.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClassStatement
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_84.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilySignsDimensionCount
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR

theorem GlobalTheory.RelabDR.relabel_diffPolDR : ∀ (D : D7) (O : Setup D), ∃ (ix : GlobalTheory.EigWhole.Var O → Letter O.S.Dw ⊕ Letter O.S.Dw) (sg : GlobalTheory.EigWhole.Var O → ℤ) (n e : ℕ) (Q : MvPolynomial (Letter O.S.Dw) ℝ), n + 1 = dimGr D.what₂.Tau O.N O.j ∧ n + 1 + e = dimFl D.what₂.Tau O.N ∧ (∀ i, sg i = 1 ∨ sg i = -1) ∧ (∀ (R : ℝ) i, (∃ z, ix i = .inl z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inl (z.1, (z.2 : ℕ))) (sg i)) ∨ ∃ z k, ix i = .inr z ∧ (letters O.S.Dw)[k]? = some z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inr k) (sg i)) ∧ Q.IsHomogeneous e ∧ GlobalTheory.GoodMetric.antisymm Q = 0 ∧ (GlobalTheory.EigWholeDR.diffPolDR O).IsHomogeneous (n + 1 + e + 1) ∧ aeval (fun i => (C (sg i : ℝ) * X (ix i) : MvPolynomial (Letter O.S.Dw ⊕ Letter O.S.Dw) ℝ)) (GlobalTheory.EigWholeDR.diffPolDR O) = (∑ z, X (Sum.inr z) ^ 2 - ∑ z, X (Sum.inl z) ^ 2) * rename Sum.inl ((∑ z, X z) ^ n * Q) := by sorry
