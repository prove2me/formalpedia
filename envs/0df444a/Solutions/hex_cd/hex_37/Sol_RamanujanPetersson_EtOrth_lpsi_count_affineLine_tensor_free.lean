-- Prove2me | solution 1 for RamanujanPetersson.EtOrth.lpsi_count_affineLine_tensor_free
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T20:34:37.424067+00:00
-- url     : https://prove2.me/submissions/297baa56-31f7-47ed-a7ab-c57e88656b26

import Mathlib
import Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011
import Definitions.hex_27.hex_1f.Def_RPLib_FX_EtOrthCnt_001

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (f : K[X]) (h1 : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (M : Type) [AddCommGroup M] [Module Λ M] (r : ℕ) (b : Module.Basis (Fin r) Λ M) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 0) ∧
    Nonempty (Module.Basis (Fin r × Fin (f.natDegree - 1)) Λ ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 1)) := by
  have : Fact l.Prime := ⟨hl⟩
  exact RamanujanPetersson.EtOrth.lpsiCountM Fq K Λ ψ f h1 hpN l hlK m hΛ hψ lam hlam b
