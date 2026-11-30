-- Prove2me | Theorems.hex_18.hex_ba.Thm_GlobalTheory_CompanionTheory_SwapRoot_Unip_sR_uR_mul_unip
-- name    : GlobalTheory.CompanionTheory.SwapRoot.Unip.sR_uR_mul_unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:19.894639+00:00
-- url     : https://prove2.me/theorems/18bacafd-9503-5fe5-99db-46d0ba8e65e2
-- title:
--   Unip: s R u R mul unip
-- statement:
--   The Unip construction uses the s R u R mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootUnipotentShift.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootUnipotentShift.lean#L41-L44

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_55.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryRootEmbedding
import Definitions.hex_9f.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangular
import Definitions.hex_0c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShift
import Theorems.hex_d5.hex_f2.Thm_UpperTheory_Reformulated_B_AntidiagonalWeylElement_sR_uR_mul_unip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Unip
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.Unip.sR_uR_mul_unip : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (v : GU σ n), IsUnipU v →
    ∃ y : L, ∀ x : L, ∃ b : GU σ n, IsUnipU b ∧
      sR σ hσ a h * uR σ hσ a h x * v = b * (sR σ hσ a h * uR σ hσ a h (x + y)) := by sorry
