-- Prove2me | Theorems.hex_3a.hex_2a.Thm_GlobalTheory_SumIndex_relIndex_iSup_map_eq_pow
-- name    : GlobalTheory.SumIndex.relIndex_iSup_map_eq_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:05.825409+00:00
-- url     : https://prove2.me/theorems/3a2afce7-c5d3-4f25-b515-191610c01742
-- title:
--   Sum Index: rel Index i Sup map eq pow
-- statement:
--   The Sum Index construction uses the rel Index i Sup map eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexISupMapEqPow.lean#L34-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexISupMapEqPow.lean#L34-L92

import Mathlib
import Definitions.hex_cf.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexISupMapEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.SumIndex

theorem GlobalTheory.SumIndex.relIndex_iSup_map_eq_pow : ∀ (K : Type) [Field K] [NumberField K] (W V : Type) [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (p : ℕ)
  (M : Fin p → (W →ₗ[K] V)) (ℓ N : Submodule (𝓞 K) W), N ≤ ℓ → (∀ a, Function.Injective (M a)) →
  iSupIndep (fun a => Submodule.span K ((ℓ.map ((M a).restrictScalars (𝓞 K)) : Submodule (𝓞 K) V) : Set V)) →
  (⨆ a, N.map ((M a).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
      (⨆ a, ℓ.map ((M a).restrictScalars (𝓞 K))).toAddSubgroup =
    (N.toAddSubgroup.relIndex ℓ.toAddSubgroup) ^ p := by sorry
