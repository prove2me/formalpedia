-- Prove2me | Theorems.hex_17.hex_b2.Thm_Formalism_L2_PairingIndexBounds_Eq_sumU_pull
-- name    : Formalism.L2.PairingIndexBounds.Eq.sumU_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:49.178128+00:00
-- url     : https://prove2.me/theorems/17b25b70-cf37-5fd1-83e4-d81738f84504
-- title:
--   Eq: sum U pull
-- statement:
--   The Eq construction uses the sum U pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SemiCharImg.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SemiCharImg.lean#L54-L61

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)

theorem Formalism.L2.PairingIndexBounds.Eq.sumU_pull (hI : IsIsom H H (δ : V →ₗ[ℂ] V)) (hα : ∀ x, α (δ x) = α x) (S : Finset V) (F : V → ℂ) (z : V) :
    pullInv δ (sumU H α S F) z = sumU H α (S.image δ) (pullInv δ F) z := by sorry
