-- Prove2me | Theorems.hex_0b.hex_52.Thm_GlobalTheory_CompanionTheory_LCDer_secI_eq_G
-- name    : GlobalTheory.CompanionTheory.LCDer.secI_eq_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:18.239155+00:00
-- url     : https://prove2.me/theorems/0b5216b6-1958-5f67-87b7-ae943355edb3
-- title:
--   LCDer: sec I eq G
-- statement:
--   The LCDer construction uses the sec I eq G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L142-L144

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer

theorem GlobalTheory.CompanionTheory.LCDer.secI_eq_G (k : ℕ) (Q : Sw) (M : complexMatrix3) (hM : (Matrix.of M).det ≠ 0) (p : M22 × ℂ) :
    secI k Q (gl M hM) p = G k Q M p := by sorry
