-- Prove2me | Theorems.hex_0c.hex_51.Thm_GlobalTheory_PlaneSkewSplit_exists_complement
-- name    : GlobalTheory.PlaneSkewSplit.exists_complement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:00.742928+00:00
-- url     : https://prove2.me/theorems/0c517f9e-4b11-53aa-b08a-04cf62e17a86
-- title:
--   Plane Skew Split: exists complement
-- statement:
--   The Plane Skew Split construction uses the exists complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L107-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L107-L157

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewSplit
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.PlaneSkewSplit.exists_complement : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n₁ : ℕ)
    (J : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E) (x y : Fin (n₁ + 2) → E),
    form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 → form σ J y x = -1 →
    ∃ ι : Matrix (Fin (n₁ + 2)) (Fin n₁) E, (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) ∧
      Function.Injective ι.mulVec ∧ ∀ z, ∃ u, z = form σ J z y • x + ι *ᵥ u + (-form σ J z x) • y := by sorry
