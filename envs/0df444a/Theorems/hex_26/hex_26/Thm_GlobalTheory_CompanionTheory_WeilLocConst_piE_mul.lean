-- Prove2me | Theorems.hex_26.hex_26.Thm_GlobalTheory_CompanionTheory_WeilLocConst_piE_mul
-- name    : GlobalTheory.CompanionTheory.WeilLocConst.piE_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:55:22.444978+00:00
-- url     : https://prove2.me/theorems/2626288c-d140-5cbd-99b1-33b67598ae83
-- title:
--   Weil Loc Const: pi E mul
-- statement:
--   The Weil Loc Const construction uses the pi E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilActionLocallyConstant.lean#L24-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilActionLocallyConstant.lean#L24-L88

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_74.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSmoothnessHypothesis
import Definitions.hex_df.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open scoped Topology
open Filter Matrix Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.WeilSmooth GlobalTheory.CompanionTheory.WeilPiRep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilLocConst

theorem GlobalTheory.CompanionTheory.WeilLocConst.piE_mul : GL2LocalData.ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η =>
    ∀ c : Eˣ →* ℂˣ, ∀ Φ ∈ GL2LocalData.SBc F E c, ∀ g h : GL (Fin 2) F,
      (∃ t : Eˣ, Algebra.norm F (t : E) = (g.val).det) →
      (∃ t : Eˣ, Algebra.norm F (t : E) = (h.val).det) →
      GL2LocalData.piE E χ σ η c (g * h) Φ = GL2LocalData.piE E χ σ η c g (GL2LocalData.piE E χ σ η c h Φ) := by sorry
