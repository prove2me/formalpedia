-- Prove2me | Theorems.hex_33.hex_a9.Thm_GlobalTheory_JetIntegral_epsPt_pullback
-- name    : GlobalTheory.JetIntegral.epsPt_pullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:11:46.212221+00:00
-- url     : https://prove2.me/theorems/33a99ea8-ebd8-5156-ad87-506ff8d47898
-- title:
--   Jet Integral: eps Pt pullback
-- statement:
--   The Jet Integral construction uses the eps Pt pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L267-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L267-L280

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]

theorem GlobalTheory.JetIntegral.epsPt_pullback {R' : Type} [CommRing R'] {G' : Over (Sp R')} [GrpObj G'] {f : R →+* R'}
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G (spMap f) φ) {Y : epsR R ⟶ G} {y : epsR R' ⟶ G'}
    (h : IsVecOver f φ Y y) (k : ℕ) :
    (epsPt y k).left ≫ φ = spMap (epsMap f k) ≫ (epsPt Y k).left := by sorry
