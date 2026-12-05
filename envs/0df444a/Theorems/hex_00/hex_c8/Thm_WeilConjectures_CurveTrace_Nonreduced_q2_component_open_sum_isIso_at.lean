-- Prove2me | Theorems.hex_00.hex_c8.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_sum_isIso_at
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_isIso_at
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:09.721606+00:00
-- url     : https://prove2.me/theorems/00c89750-42fb-51a9-8382-58142cb7c5f0
-- title:
--   The sum of the component inclusions is an isomorphism on stalks over their union
-- statement:
--   Let $j:X\to P$ be an open immersion, $X$ with finitely many irreducible components, nonempty opens $U_i$ in each component $i$, and $n$ with the restrictions of $\mu_n$ to the $U_i$ isomorphisms. At every geometric point $s$ of $P$ lying in some $j(U_i)$, the stalk of $\bigoplus_i(jU_i)_!\mu_n\to j_!\mu_n$ is an isomorphism.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.70.3 (tag 03S5), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_isIso_at {X P : Scheme.{0}} (j : X ⟶ P)
    [IsOpenImmersion j] [Fintype (irreducibleComponents X)] (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty) (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X))
    (n : ℕ) [∀ i, IsIso (muRestriction (U i).ι n)]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P)
    (hActive : ∃ i, s default ∈ Set.range ((U i).ι ≫ j)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map
      (biproduct.desc (fun i => q2OpenSheafMap (U i).ι j n))) := by sorry
