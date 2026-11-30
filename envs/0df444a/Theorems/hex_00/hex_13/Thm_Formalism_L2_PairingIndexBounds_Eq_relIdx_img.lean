-- Prove2me | Theorems.hex_00.hex_13.Thm_Formalism_L2_PairingIndexBounds_Eq_relIdx_img
-- name    : Formalism.L2.PairingIndexBounds.Eq.relIdx_img
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:07.639287+00:00
-- url     : https://prove2.me/theorems/0013acae-899d-4ab2-bcdc-0c01996a9811
-- title:
--   Eq: rel Idx img
-- statement:
--   The Eq construction uses the rel Idx img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SemiCharImg.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SemiCharImg.lean#L50-L52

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

theorem Formalism.L2.PairingIndexBounds.Eq.relIdx_img (Λ₁ Λ₂ : AddSubgroup V) :
    relIdx (imgLat (δ : V →ₗ[ℂ] V) Λ₁) (imgLat (δ : V →ₗ[ℂ] V) Λ₂) = relIdx Λ₁ Λ₂ := by sorry
