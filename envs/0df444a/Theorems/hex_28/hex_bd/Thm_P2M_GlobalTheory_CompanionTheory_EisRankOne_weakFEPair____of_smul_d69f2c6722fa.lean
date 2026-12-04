-- Prove2me | Theorems.hex_28.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_EisRankOne_weakFEPair____of_smul_d69f2c6722fa
-- name    : P2M_GlobalTheory_CompanionTheory_EisRankOne_weakFEPair____of_smul_d69f2c6722fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:15.76549+00:00
-- url     : https://prove2.me/theorems/28bdf462-459d-504e-ba37-589b7c45949d
-- title:
--   P2 M Global Theory Companion Theory Eis Rank One weak FEPair    of smul d69f2c6722fa: P2 M Global Theory Companion Theory Eis Rank One weak FEPair    of smul d69f2c6722fa
-- statement:
--   The P2 M Global Theory Companion Theory Eis Rank One weak FEPair    of smul d69f2c6722fa construction uses the P2 M Global Theory Companion Theory Eis Rank One weak FEPair    of smul d69f2c6722fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsSide.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsSide.lean#L8-L18

import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_23.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRankOne

theorem P2M_GlobalTheory_CompanionTheory_EisRankOne_weakFEPair____of_smul_d69f2c6722fa (P Q : WeakFEPair ℂ) (c : ℂ) (hf : Q.f = c • P.f)
    (hg : Q.g = c • P.g) (hk : Q.k = P.k) (hε : Q.ε = P.ε) (hf₀ : Q.f₀ = c • P.f₀)
    (hg₀ : Q.g₀ = c • P.g₀) : Q.Λ₀ = c • P.Λ₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«EisRankOne».«weakFEPair_Λ₀_of_smul» := P2M_GlobalTheory_CompanionTheory_EisRankOne_weakFEPair____of_smul_d69f2c6722fa
