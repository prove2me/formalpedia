-- Prove2me | Theorems.hex_12.hex_79.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibOnto_mirProj_uM
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.FibOnto.mirProj_uM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:16.745352+00:00
-- url     : https://prove2.me/theorems/12797bc8-458b-542a-b6c3-a1892710d7eb
-- title:
--   Fib Onto: mir Proj u M
-- statement:
--   The Fib Onto construction uses the mir Proj u M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UMLeviMulUMLevi.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UMLeviMulUMLevi.lean#L29-L30

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_e7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProj
import Definitions.hex_ba.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UMLeviMulUMLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
noncomputable section
open ValuativeRel Topology GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibOnto
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPsiPG.FibOnto.mirProj_uM (n : ℕ) (y : Fin n → k) : mirabolicProjection k n (uM k n y) = 1 := by sorry
