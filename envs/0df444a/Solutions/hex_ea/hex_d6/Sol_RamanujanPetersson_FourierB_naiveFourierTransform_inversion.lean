-- Prove2me | solution 1 for RamanujanPetersson.FourierB.naiveFourierTransform_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T22:28:42.764042+00:00
-- url     : https://prove2.me/submissions/9b41d473-ac98-4434-991b-b66d35df5bf1

import Mathlib
import Definitions.hex_37.hex_1d.Def_RPLib_FX_FourB_013
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (hψ : ∃ a, IsUnit (ψ a - 1))
    (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : RamanujanPetersson.EtH2W.UpperNoFix K G 1)
    (hGf : ∀ y : A1 K, IsClosed ({y} : Set (A1 K)) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G)) :
    Nonempty ((((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj
      (lineSh Fq K Λ ψ 0 (-(γA K[X] X))
        ((((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj (lineSh Fq K Λ ψ 0 (γA K[X] X) G))) ≅ G) := by
  exact ⟨RamanujanPetersson.FourierB.nftInvIsoGeom Fq K Λ ψ p l hl m
    (fun x => by rw [nsmul_eq_mul, hΛ, zero_mul]) hψ G hG hGb hGf⟩
