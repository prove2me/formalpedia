-- Prove2me | Theorems.hex_17.hex_a2.Thm_GlobalTheory_Mean4_exists_setup_core
-- name    : GlobalTheory.Mean4.exists_setup_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:51:58.453484+00:00
-- url     : https://prove2.me/theorems/17a2faaf-08bc-5745-a513-c81f0c685b36
-- title:
--   Mean4: exists setup core
-- statement:
--   The Mean4 construction uses the exists setup core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSetupCore.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSetupCore.lean#L13-L24

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationDataStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_ab.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSnc
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O

theorem GlobalTheory.Mean4.exists_setup_core : ∀ D : D7, (∀ (O : Setup D) (x : ToroidalCompactificationData O.s), ∃ P h, (O.withCore x P h).CoreWith x P) ∧ ∀ (A : Amb D) (N j : ℕ) (h : 1 ≤ j ∧ j < N) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (Φ : s.Flag) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)), ∃ (ng : NgPkg) (k : Kit s L (cxSt D.what₂.LL) jC ng) (adm : AdmSt D N j jC) (met : MetIn k.Φ), k.Φ = Φ ∧ (Setup.ofKit h k adm met).Core := by sorry
