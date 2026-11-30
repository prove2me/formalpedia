-- Prove2me | Theorems.hex_3f.hex_41.Thm_GlobalTheory_SlopeDifferent_slope_sq_sub_le_of_different_smul
-- name    : GlobalTheory.SlopeDifferent.slope_sq_sub_le_of_different_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:15.018017+00:00
-- url     : https://prove2.me/theorems/3f419f08-5945-5d6e-b8ab-54eb29b99965
-- title:
--   Slope Different: slope sq sub le of different smul
-- statement:
--   The Slope Different construction uses the slope sq sub le of different smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfDifferentSmul.lean#L31-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfDifferentSmul.lean#L31-L196

import Mathlib
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
import Definitions.hex_32.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfDifferentSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt GlobalTheory.SlopeGalois
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeDifferent

theorem GlobalTheory.SlopeDifferent.slope_sq_sub_le_of_different_smul {K K' V V' : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Field K'] [NumberField K'] [Algebra K K'] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K' V'] [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V']
    (N : (K →+* ℂ) → V → ℝ) (N' : (K' →+* ℂ) → V' → ℝ) (ι : V →ₛₗ[algebraMap K K'] V') (L : Submodule (𝓞 K) V)
    (M : Submodule (𝓞 K') V') (hGr : HasGram N) (hGr' : HasGram N')
    (hc : ∀ σ x, N ((starRingEnd ℂ).comp σ) x = N σ x)
    (hli : ∀ (n : ℕ) (b : Fin n → V), LinearIndependent K b → LinearIndependent K' (fun k => ι (b k)))
    (hM : M.FG) (hN : ∀ σ' x, N' σ' (ι x) = N (σ'.comp (algebraMap K K')) x) (hιM : ∀ x ∈ L, ι x ∈ M)
    (hDiff : ∀ δ ∈ differentIdeal ℤ (𝓞 K'), ∀ g ∈ M, δ • g ∈ Submodule.span (𝓞 K') (ι '' (L : Set V))) :
    slope_sq N' M - 2 * (Real.log |(discr K' : ℝ)| / Module.finrank ℚ K') ≤ slope_sq N L := by sorry
