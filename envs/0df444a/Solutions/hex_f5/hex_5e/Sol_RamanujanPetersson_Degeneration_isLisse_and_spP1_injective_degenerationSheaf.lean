-- Prove2me | solution 1 for RamanujanPetersson.Degeneration.isLisse_and_spP1_injective_degenerationSheaf
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T17:00:44.025366+00:00
-- url     : https://prove2.me/submissions/08d7a999-bfce-46d9-9dc8-8f32f101d122

import Mathlib
import Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Degeneration

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ n : ℕ, Nonempty (Module.Basis (Fin (n + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N r : ℕ)
    (hK : ∀ a : K, a ≠ 0 → Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ
      (F ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X ^ N))) 1)))
    (H : EtSh Λ (A1 K))
    (hH : H = (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj
      (famSh Fq K Λ ψ (A1.toSpecK K) (famFn K (A1.toSpecK K) 0 (X ^ N) 0 (γA K[X] X) 0) F))
    {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (FK : Type) [Field FK] [Algebra A FK]
    [IsFractionRing A FK] (j : Spec (CommRingCat.of A) ⟶ P1 K) [IsOpenImmersion j]
    (ι : Spec (CommRingCat.of A) ⟶ A1 K) [IsOpenImmersion ι] (hX : IsUnit (ι.appTop.hom (γA K[X] X)))
    (s : P1 K) (hs : IsClosed ({s} : Set (P1 K)))
    (hfs : pullback.fst (p1Chart K s) j = pullback.snd (p1Chart K s) j ≫ ι) :
    ∃ hG : IsLisse Λ ((pull ι Λ).obj H),
      Function.Injective (RamanujanPetersson.EtArithC2.spP1 FK j s hs H ((pull ι Λ).obj H) hG
        (eDeg j s ι hfs Λ H)) := by
  subst hH
  exact ⟨HdegU_isLisse Fq K Λ ψ p l hl m hΛ ι hX j F hFl hF N r hK,
    k7_spP1_injective Fq K Λ ψ p l hl m hΛ FK j s hs ι hfs hX F hFl hF N r hK⟩
