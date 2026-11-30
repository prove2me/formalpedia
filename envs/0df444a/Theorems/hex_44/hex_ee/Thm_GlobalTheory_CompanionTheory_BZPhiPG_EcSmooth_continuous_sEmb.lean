-- Prove2me | Theorems.hex_44.hex_ee.Thm_GlobalTheory_CompanionTheory_BZPhiPG_EcSmooth_continuous_sEmb
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth.continuous_sEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:49:47.536138+00:00
-- url     : https://prove2.me/theorems/44ee4f86-9e65-4133-815a-224a788b8dac
-- title:
--   Ec Smooth: continuous s Emb
-- statement:
--   The Ec Smooth construction uses the continuous s Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenRightInvarianceLocalCoefficient.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenRightInvarianceLocalCoefficient.lean#L27-L29

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_b7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth

theorem GlobalTheory.CompanionTheory.BZPhiPG.EcSmooth.continuous_sEmb (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) : Continuous (sEmb k n) := by sorry
