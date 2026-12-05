-- Prove2me | Theorems.hex_04.hex_bb.Thm_WeilConjectures_Etale_tHensLocalization_abhyankar_hypotheses
-- name    : WeilConjectures.Etale.tHensLocalization_abhyankar_hypotheses
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:05.365795+00:00
-- url     : https://prove2.me/theorems/04bb57cd-d7b3-58f6-8b6e-cbba43ca875a
-- title:
--   The hypotheses of Abhyankar's lemma for $A\{t\}$ localized at a height one prime
-- statement:
--   For a ring $A$ and an ideal $I$, $A\{t\}$ (Lean `THens A I`) denotes the henselization of the pair $(A[t],I[t]+(t))$, with $A\to A\{t\}$ (`tBase`). Let $A$ be a noetherian integrally closed henselian local domain, $\mathfrak p$ a prime with $\pi\neq0$ in $\mathfrak p$ generating $\mathfrak pA_{\mathfrak p}$, $n$ invertible in $A$, $R$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$, and $\varpi$ the image of $\pi$. Then $R$ is a noetherian domain with $n$ invertible, $R[x]/(x^n-\varpi)$ is an integrally closed domain, regular of dimension $2$ at its maximal ideals containing $x$, and $R_{\mathfrak q}$ is a discrete valuation ring with uniformizer $\varpi$ for every non-maximal prime $\mathfrak q\ni\varpi$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemmas 46.12 (tag 0AH1) and 46.13 (tag 07QQ), p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHensLocalization_abhyankar_hypotheses (A : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [HenselianLocalRing A] (p : Ideal A) [p.IsPrime]
    (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [hloc : IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ) :
    ∃ _ : IsDomain R, IsNoetherianRing R ∧ IsUnit (n : R) ∧ IsDomain (AdjoinRoot f) ∧
      IsIntegrallyClosed (AdjoinRoot f) ∧
      (∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal], AdjoinRoot.root f ∈ m →
        IsRegularLocalRing (Localization.AtPrime m) ∧
          ringKrullDim (Localization.AtPrime m) = 2) ∧
      ∀ (𝔭 : Ideal R) [𝔭.IsPrime], ϖ ∈ 𝔭 → ¬ 𝔭.IsMaximal →
        IsDiscreteValuationRing (Localization.AtPrime 𝔭) ∧
          Irreducible (algebraMap R (Localization.AtPrime 𝔭) ϖ) := by sorry
