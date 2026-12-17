-- Prove2me | Theorems.hex_17.hex_b7.Thm_Young_Hybrid_pair_step
-- name    : Young.Hybrid.pair_step
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:33.018219+00:00
-- url     : https://prove2.me/theorems/17b7b600-ed5b-584b-8ee4-b3e62636f6d9
-- title:
--   One outer tuple of Lemma 4.11, with the levels written out
-- statement:
--   One outer tuple of Lemma 4.11, with the levels written out.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairDecomp`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairDecomp.lean#L64-L92

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset DirichletCharacter
open Young
open Young.Hybrid

theorem Young.Hybrid.pair_step (k : ℕ) (hk : k ≠ 0) {P₁ P₂ R a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hR : R ≠ 0)
    (h₁ : Nat.Coprime a (P₁ * R)) (h₂ : Nat.Coprime b (P₂ * R)) (h₁' : Nat.Coprime P₁ R)
    (h₂' : Nat.Coprime P₂ R)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ χ₁ : DirichletCharacter ℂ (a * (P₁ * R)), ∑ χ₂ : DirichletCharacter ℂ (b * (P₂ * R)),
        ∑ θ₁ : DirichletCharacter ℂ k, ∑ θ₂ : DirichletCharacter ℂ k,
          F (a * (P₁ * R)) χ₁ θ₁ (b * (P₂ * R)) χ₂ θ₂ =
      ∑ χ₁' : DirichletCharacter ℂ a, ∑ ζ₁ : DirichletCharacter ℂ P₁,
        ∑ χ₂' : DirichletCharacter ℂ b, ∑ ζ₂ : DirichletCharacter ℂ P₂,
          ∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦
            ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
              F (a * (P₁ * R)) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                (b * (P₂ * R)) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by sorry
