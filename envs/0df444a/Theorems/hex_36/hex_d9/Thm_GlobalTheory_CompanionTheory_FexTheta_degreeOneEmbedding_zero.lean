-- Prove2me | Theorems.hex_36.hex_d9.Thm_GlobalTheory_CompanionTheory_FexTheta_degreeOneEmbedding_zero
-- name    : GlobalTheory.CompanionTheory.FexTheta.degreeOneEmbedding_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:31.048217+00:00
-- url     : https://prove2.me/theorems/36d9d420-1201-5830-a258-0b04bc57d823
-- title:
--   Fex Theta: degree One Embedding zero
-- statement:
--   The Fex Theta construction uses the degree One Embedding zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitValueZeroDiagonalNorm.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitValueZeroDiagonalNorm.lean#L21-L24

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
import Definitions.hex_43.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitValueZeroDiagonalNorm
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
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.FexTheta.degreeOneEmbedding_zero (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] : dg1 v w (0 : K) = 0 := by sorry
