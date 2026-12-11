-- Prove2me | Theorems.hex_40.hex_56.Thm_BipartiteQS_SchurWeyl_theorem_1_3
-- name    : BipartiteQS.SchurWeyl.theorem_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:59:55.897595+00:00
-- url     : https://prove2.me/theorems/40565ed5-5618-55db-98f8-6962ee0221d3
-- title:
--   Theorem 1.3 — minimal projections ↔ irreducible representations; minimal central projections ↔ irreducible representations; they are $\frac{d_\alpha}{|G|}\chi_\alpha$
-- statement:
--   Let $G$ be a finite group. Map a minimal projection $p\in\mathcal A(G)$ to the equivalence class of the irreducible representations $\rho$ with $\rho(p)\neq0$. Then:
--
--   (i) The map is well defined. Every minimal projection has an associated irreducible representation, and any two associated irreducible representations are equivalent.
--   (ii) Every irreducible representation is associated with some minimal projection.
--   (iii) If $\rho$ is associated with the minimal projection $p$, a minimal projection $q$ is equivalent to $p$ iff $\rho(q)\neq0$.
--
--   So the map is a one-to-one correspondence between equivalence classes of minimal projections and irreducible representations.
--
--   (iv) Every minimal central projection is associated with an irreducible representation, unique up to equivalence.
--   (v) Every irreducible representation is associated with exactly one minimal central projection.
--
--   So the same map is a one-to-one correspondence between minimal central projections and irreducible representations.
--
--   (vi) The minimal central projections are exactly the elements $\frac{d_\alpha}{|G|}\chi_\alpha=\sum_g\frac{d_\alpha}{|G|}\chi_\alpha(g)\,g$ of (1.1), where $\chi_\alpha$ is the character of an irreducible representation of dimension $d_\alpha$.
--
--   Differences from the source:
--   - reading: “one-to-one correspondence” (no map named) → the map p ↦ class of irreducible ρ with ρ(p) ≠ 0, stated as well defined, surjective and injective on classes; reason: the proof (p. 4) attaches to p the unique α with p_α ≠ 0, i.e. ρ_α(p) ≠ 0; a bare bijection of cardinalities would be contentless
--   - reading: “the minimal central projections are given by d_α/|G| χ_α” (1.1) → set equality: c is a minimal central projection iff c = ∑_g (d_ρ/|G|) χ_ρ(g) g for an irreducible ρ; reason: the printed element carries no complex conjugate, so it is the central projection of the dual class α*; the printed sentence describes the set, which is the same set since α ↦ α* is a bijection of Ĝ
--   - encoding: representations of G on finite-dimensional complex vector spaces → Representation ℂ G V on V : Type with [FiniteDimensional ℂ V]; reason: Lean convention (universe 0); every finite-dimensional complex representation is isomorphic to one on such a type
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 1.3, p. 4

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

/-- **Theorem 1.3** (Christandl, arXiv:quant-ph/0604183v1, p. 4). Let `G` be a finite group.
The correspondence `p ↦` (the class of irreducible representations `ρ` with `ρ(p) ≠ 0`) is:
(i) well defined on minimal projections: every minimal projection is associated with an
irreducible representation, and any two irreducible representations associated with it are
equivalent; (ii) surjective: every irreducible representation is associated with a minimal
projection; (iii) it identifies exactly the equivalent minimal projections — so it is a
one-to-one correspondence between equivalence classes of minimal projections and irreducible
representations. (iv)–(v) The same map is a one-to-one correspondence between minimal central
projections and irreducible representations. (vi) The minimal central projections are exactly
the elements `(d_α/|G|) χ_α` (1.1), `χ_α` the character of an irreducible representation of
dimension `d_α`. All representations are on finite-dimensional complex spaces. -/
theorem theorem_1_3 (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    -- (i) minimal projections: existence and uniqueness of the associated irreducible class
    (∀ p : MonoidAlgebra ℂ G, IsMinimalProjection p →
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
          (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ AssociatedWith ρ p) ∧
      ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
        ρ.IsIrreducible → σ.IsIrreducible → AssociatedWith ρ p → AssociatedWith σ p →
          Nonempty (Representation.Equiv ρ σ)) ∧
    -- (ii) every irreducible representation is associated with a minimal projection
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible →
          ∃ p : MonoidAlgebra ℂ G, IsMinimalProjection p ∧ AssociatedWith ρ p) ∧
    -- (iii) two minimal projections are equivalent iff they have the same irreducible class
    (∀ p q : MonoidAlgebra ℂ G, IsMinimalProjection p → IsMinimalProjection q →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → AssociatedWith ρ p →
          (ProjEquivalent p q ↔ AssociatedWith ρ q)) ∧
    -- (iv) minimal central projections: existence and uniqueness of the irreducible class
    (∀ c : MonoidAlgebra ℂ G, IsMinimalCentralProjection c →
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
          (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ AssociatedWith ρ c) ∧
      ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
        ρ.IsIrreducible → σ.IsIrreducible → AssociatedWith ρ c → AssociatedWith σ c →
          Nonempty (Representation.Equiv ρ σ)) ∧
    -- (v) every irreducible representation is associated with exactly one minimal central
    -- projection
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible →
          ∃! c : MonoidAlgebra ℂ G, IsMinimalCentralProjection c ∧ AssociatedWith ρ c) ∧
    -- (vi) (1.1): the minimal central projections are the elements `(d_α/|G|) χ_α`
    (∀ c : MonoidAlgebra ℂ G, IsMinimalCentralProjection c ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ c = charProjection ρ) := by sorry

end BipartiteQS.SchurWeyl
