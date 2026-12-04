-- Prove2me | Theorems.hex_11.hex_ae.Thm_GlobalTheory_CompanionTheory_GunrNu_nuPow
-- name    : GlobalTheory.CompanionTheory.GunrNu.nuPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:12:51.380235+00:00
-- url     : https://prove2.me/theorems/11ae3da8-786d-57bf-bf5f-99be5360b281
-- title:
--   Gunr Nu: nu Pow
-- statement:
--   The Gunr Nu construction uses the nu Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityPowerFormula.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityPowerFormula.lean#L28-L41

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_c2.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuotientCardStatement
import Definitions.hex_0b.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMatrixDiagonalizableStatement
import Definitions.hex_83.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRangeMulQuotientBoundedLevel
import Definitions.hex_6e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityReductionDiagonalProdStatement
import Definitions.hex_ad.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityPowerFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.SiegLoc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNu

theorem GlobalTheory.CompanionTheory.GunrNu.nuPow : PositivityTheory.SiegelWeilFormula.Gunr.NuPow := by sorry
