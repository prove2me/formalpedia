-- Prove2me | Theorems.hex_16.hex_fb.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_J_sqrt_pow__824a1545a747
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_J_sqrt_pow__824a1545a747
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:26.257905+00:00
-- url     : https://prove2.me/theorems/16fb060c-5ee6-551a-919f-a12dc1de9e30
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq J sqrt pow  824a1545a747: P2 M Formalism L2 Pairing Index Bounds Eq J sqrt pow  824a1545a747
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq J sqrt pow  824a1545a747 construction uses the P2 M Formalism L2 Pairing Index Bounds Eq J sqrt pow  824a1545a747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MemImgLatIff.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MemImgLatIff.lean#L88-L91

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
variable {e : V ≃ₗ[ℂ] (ι → V₁)} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ} {α₁ : V₁ → ℂ}
  {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_J_sqrt_pow__824a1545a747 (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : Real.sqrt (a ^ n) = Real.sqrt a ^ n := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«J».«sqrt_pow'» := P2M_Formalism_L2_PairingIndexBounds_Eq_J_sqrt_pow__824a1545a747
