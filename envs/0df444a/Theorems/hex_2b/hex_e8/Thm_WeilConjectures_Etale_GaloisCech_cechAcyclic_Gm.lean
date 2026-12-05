-- Prove2me | Theorems.hex_2b.hex_e8.Thm_WeilConjectures_Etale_GaloisCech_cechAcyclic_Gm
-- name    : WeilConjectures.Etale.GaloisCech.cechAcyclic_Gm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:42.44416+00:00
-- url     : https://prove2.me/theorems/2be809ea-7a61-517b-bb44-4d4ec8fea705
-- title:
--   $\mathbb G_m$ is Čech-acyclic for a Galois covering of a norm-surjective field
-- statement:
--   Let $K$ be a field, $K\subseteq A\subseteq B$ finite separable extensions with $B/A$ Galois. `NormClass C` means: $C$ is a class of fields stable under finite extensions such that, for every cyclic Galois extension $L/K$ with $K\in C$, every nonzero element of $K$ is a norm from $L$. If $A\in C$, then $\mathbb G_m$ on $(\operatorname{Spec}K)_{ét}$ is Čech-acyclic for the one-member covering $\operatorname{Spec}B\to\operatorname{Spec}A$: every Čech cocycle of positive degree is a coboundary.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
import Definitions.hex_7b.hex_a4.Def_WeilConjectures_GaloisCohomology_Vanishing

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.GaloisCech
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.GaloisCohomology
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K]
variable (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B] [Algebra A B]
  [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]
variable [FiniteDimensional A B] [IsGalois A B] (n : ℕ)

theorem WeilConjectures.Etale.GaloisCech.cechAcyclic_Gm {C : ∀ (L : Type) [Field L], Prop} (hC : NormClass C) (hA : C A) :
    Cech.CechAcyclic (galoisFamily K A B) (Gm (SpecK K)).obj := by sorry
