-- Prove2me | Theorems.hex_43.hex_02.Thm_GlobalTheory_CompanionTheory_BZMir_twKer_derUnip_eq_top_of_isCuspidal
-- name    : GlobalTheory.CompanionTheory.BZMir.twKer_derUnip_eq_top_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:24.645563+00:00
-- url     : https://prove2.me/theorems/43026e8c-7ee9-50bb-be4a-bc5f62989ec1
-- title:
--   BZMir: tw Ker der Unip eq top of is Cuspidal
-- statement:
--   The BZMir construction uses the tw Ker der Unip eq top of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistedKernelTop.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistedKernelTop.lean#L113-L124

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_48.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir

theorem GlobalTheory.CompanionTheory.BZMir.twKer_derUnip_eq_top_of_isCuspidal : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (N n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsCuspidal π → 1 ≤ n → n < N →
      twKer π (derUnip k N n) (derChar k ψ N n) = ⊤ := by sorry
