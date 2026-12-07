-- Prove2me | Theorems.hex_02.hex_e7.Thm_GlobalTheory_CompanionTheory_FexTheta_StdLocal_ct_one
-- name    : GlobalTheory.CompanionTheory.FexTheta.StdLocal.ct_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:52.348169+00:00
-- url     : https://prove2.me/theorems/02e70ae5-3af7-5bd1-b8b4-8f6a4b039724
-- title:
--   Std Local: ct one
-- statement:
--   The Std Local construction uses the ct one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLocalCoefficientValues.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLocalCoefficientValues.lean#L21-L22

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_64.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValues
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.StdLocal
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.FexTheta.StdLocal.ct_one {c : HeckeCharacter K} {v : Pl} (L : LM c v) : L.ct 1 = 1 := by sorry
