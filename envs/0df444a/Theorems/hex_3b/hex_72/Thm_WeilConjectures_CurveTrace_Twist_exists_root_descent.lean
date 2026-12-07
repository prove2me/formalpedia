-- Prove2me | Theorems.hex_3b.hex_72.Thm_WeilConjectures_CurveTrace_Twist_exists_root_descent
-- name    : WeilConjectures.CurveTrace.Twist.exists_root_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:54:28.439578+00:00
-- url     : https://prove2.me/theorems/3b722e5d-024c-5f8b-8b8a-d852e64de88e
-- title:
--   Under the hypotheses stated below, a twisted Frobenius endomorphism of a function field over an algebraically closed field descends to the Frobenius of a model over a field with $p^m$ elements
-- statement:
--   Let $k$ be a finite field, $K$ an algebraically closed field that is a $k$-algebra, $F_0$ a field that is a $k$-algebra satisfying `IsCurveOver k F₀`, and $F$ a field that is a $K$-algebra satisfying `IsCurveOver K F` and an $F_0$-algebra, with compatible $k$-algebra structures (scalar towers $k\to F_0\to F$ and $k\to K\to F$). Let $p$ be a prime number such that $F_0$ and $k$ have characteristic $p$, and $m$, $o$ natural numbers with $o>0$, $m>0$ and $|k|=(p^m)^o$. Let $\gamma$ be a ring automorphism of $F_0$ such that $\gamma^o=1$ and $\gamma(a)^{p^m}=a$ for every $a\in k$ (viewed in $F_0$). Suppose that $F_0$ is generated as a field over $k$ by a finite set ($h_{fg}$), and that the image of $F_0$ generates $F$ as a field over $K$ ($h_{gen}$). Let $\psi\colon F\to F$ be a $K$-algebra homomorphism such that $\psi(x)=\gamma(x)^{p^m}$ for every $x\in F_0$ (viewed in $F$) ($h_\psi$).
--
--   Then there are a finite field $E$ with $p^m$ elements and a field $F_1$ that is an $E$-algebra satisfying `IsCurveOver E F₁`, with an $F_1$-algebra structure on $F$, such that: $F_1$ is generated as a field over $E$ by a finite set; the image of $F_1$ generates $F$ as a field over $K$; and $\psi(x)=x^{|E|}$ for every $x\in F_1$ (viewed in $F$).
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
set_option autoImplicit false

set_option autoImplicit false
open IntermediateField AlgebraicCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type} {K : Type*} {F₀ F : Type u} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] [IsCurveOver k F₀] [IsCurveOver K F]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] [CharP k p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (ψ : F →ₐ[K] F) (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = algebraMap F₀ F ((γ x) ^ (p ^ m)))
include ho hcard hm hγo hγk hfg hgen hψ

theorem WeilConjectures.CurveTrace.Twist.exists_root_descent :
    ∃ (E : Type) (_ : Field E) (_ : Finite E), Nat.card E = p ^ m ∧
      ∃ (F₁ : Type u) (_ : Field F₁) (_ : Algebra E F₁) (_ : Algebra F₁ F)
        (_ : IsCurveOver E F₁),
        (∃ s : Finset F₁, adjoin E (s : Set F₁) = ⊤) ∧
        adjoin K (Set.range (algebraMap F₁ F)) = ⊤ ∧
        ∀ x : F₁, ψ (algebraMap F₁ F x) = algebraMap F₁ F (x ^ Nat.card E) := by sorry
