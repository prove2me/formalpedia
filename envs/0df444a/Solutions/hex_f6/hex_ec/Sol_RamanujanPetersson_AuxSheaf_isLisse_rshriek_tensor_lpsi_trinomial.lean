-- Prove2me | solution 1 for RamanujanPetersson.AuxSheaf.isLisse_rshriek_tensor_lpsi_trinomial
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:02:05.259664+00:00
-- url     : https://prove2.me/submissions/3037dafe-5f10-4853-bb94-ea72d5ab1fac

import Mathlib
import Definitions.hex_71.hex_1f.Def_RPLib_FX_AuxSheaf_027

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite RamanujanPetersson.EtOrth
  RamanujanPetersson.Lisse2D RamanujanPetersson.EtH2W RamanujanPetersson.AuxSheaf

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ p ∣ N)
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) (r : ℕ)
    (hFη : Nonempty (Module.Basis (Fin r) Λ (stalk Λ F (GenBr.genPt K[X]))))
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ s : ℕ, Nonempty (Module.Basis (Fin (s + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (hFb : UpperTriv K F (N : ℚ))
    (hmod : ∀ (k' : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')] [Algebra Fq k']
      [Algebra k' K] [IsScalarTower Fq k' K] [Algebra.IsAlgebraic k' K],
      ModelRep p k' K (FractionRing K[X]) (EssSurj.fibRep K[X] (FractionRing K[X]) F hFl) N)
    (G : ℕ → EtSh Λ (AnP K 2))
    (hG : ∀ q, G q = (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1)) F)) :
    IsLisse Λ (G 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (r * (N - 1))) Λ (((geomPtAt y).stalkF Λ).obj (G 1)))) ∧
      IsZero (G 0) ∧ IsZero (G 2) ∧ ∀ q : ℕ, 3 ≤ q → IsZero (G q) := by
  have hGe : G = fun q => (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1)) F) :=
    funext hG
  subst hGe
  have : Fact l.Prime := ⟨hl⟩
  have : IsNoetherianRing Λ := inferInstance
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have : ExpChar K p := ExpChar.prime (Fact.out)
  have : PerfectRing K p := inferInstance
  exact k6_of_model Fq K Λ ψ p F hFl hF N e hN he hpN l hlK m hΛ hψ lam hlam r hFη hFb hmod
