-- Prove2me | Theorems.hex_18.hex_97.Thm_GlobalTheory_UnipLine_conj_eq_pow
-- name    : GlobalTheory.UnipLine.conj_eq_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:55:40.122655+00:00
-- url     : https://prove2.me/theorems/1897d337-6272-5cb7-af23-fae0ccfd2f74
-- title:
--   Unip Line: conj eq pow
-- statement:
--   The Unip Line construction uses the conj eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L65-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFixingVectorPreserves.lean#L65-L135

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipLine.conj_eq_pow {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} {x y : Fin n → AE F E}
    {ι : Matrix (Fin n) (Fin n₁) (AE F E)}
    (hs : ∀ w, ∃ (a b : AE F E) (z : Fin n₁ → AE F E), w = a • x + ι *ᵥ z + b • y)
    (u : UA σ J) (hux : mat u *ᵥ x = x) (hui : ∀ z, ∃ a : AE F E, mat u *ᵥ (ι *ᵥ z) = ι *ᵥ z + a • x)
    (c : AE F E) (z₀ : Fin n₁ → AE F E) (huy : mat u *ᵥ y = y + c • x + ι *ᵥ z₀)
    (m m' : UA σ J) (t : ℕ) (hmx : mat m *ᵥ x = (2 : AE F E) • x) (hmy : (2 : AE F E) • (mat m *ᵥ y) = y)
    (hmi : ∀ z, mat m *ᵥ (ι *ᵥ z) = ι *ᵥ z)
    (hm'x : mat m' *ᵥ x = (t : AE F E) • x) (hm'y : (t : AE F E) • (mat m' *ᵥ y) = y)
    (hm'i : ∀ z, mat m' *ᵥ (ι *ᵥ z) = ι *ᵥ z) :
    m' * (u⁻¹ * u⁻¹ * (m * u * m⁻¹)) * m'⁻¹ = (u⁻¹ * u⁻¹ * (m * u * m⁻¹)) ^ (t ^ 2) := by sorry
