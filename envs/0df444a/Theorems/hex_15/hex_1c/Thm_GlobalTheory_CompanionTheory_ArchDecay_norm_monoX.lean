-- Prove2me | Theorems.hex_15.hex_1c.Thm_GlobalTheory_CompanionTheory_ArchDecay_norm_monoX
-- name    : GlobalTheory.CompanionTheory.ArchDecay.norm_monoX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:54.347413+00:00
-- url     : https://prove2.me/theorems/151ce96e-1936-5086-82db-7480b285ef8e
-- title:
--   Arch Decay: norm mono X
-- statement:
--   The Arch Decay construction uses the norm mono X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionLocalBoundContinuous.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionLocalBoundContinuous.lean#L27-L29

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_45.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormulaStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_e6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchDecay

theorem GlobalTheory.CompanionTheory.ArchDecay.norm_monoX (n : ℤ) (x : ℂ) : ‖monoX n x‖ = ‖x‖ ^ n.natAbs := by sorry
