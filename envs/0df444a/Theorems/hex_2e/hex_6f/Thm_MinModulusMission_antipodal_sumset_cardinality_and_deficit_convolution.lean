-- Prove2me | Theorems.hex_2e.hex_6f.Thm_MinModulusMission_antipodal_sumset_cardinality_and_deficit_convolution
-- name    : MinModulusMission.antipodal_sumset_cardinality_and_deficit_convolution
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-18T21:43:57.481009+00:00
-- url     : https://prove2.me/theorems/2e6fa31e-8dbd-4acb-a193-d1621f8d9dba
-- title:
--   Exact all-degree sumset and deficit identities under antipodal contraction
-- statement:
--   Let $g$ be an $n$-tuple in $\mathbb Z/N\mathbb Z$, with $N>0$, whose entries include $0$ and a nonzero involution $T$. Put $A=\{g_i\}$ and $B=\{2g_i\}$, and write $C_d=dA$, $D_d=dB$, with $C_0=D_0=\{0\}$. For $d\ge1$, define the set of extra paired values by
--   $$E_d=\{y\in D_d:\text{ some }x,x+T\in C_d\text{ satisfy }2x=y\}\setminus D_{d-1}.$$
--   Then, in every degree $d\ge1$,
--   $$|C_d|=|D_d|+|D_{d-1}|+|E_d|.$$
--
--   Define the signed growth margins and cumulative deficits by
--   $$\begin{aligned}
--   \delta_A(d)&=|C_d|-|C_{d-1}|-\binom nd,&
--   \delta_B(d)&=|D_d|-|D_{d-1}|-\binom{n-1}d,\\
--   \Delta_A(d)&=\sum_{j=0}^d\binom nj-|C_d|,&
--   \Delta_B(d)&=\sum_{j=0}^d\binom{n-1}j-|D_d|.
--   \end{aligned}$$
--   The exact recurrences are
--   $$\delta_A(d)=\delta_B(d)+\delta_B(d-1)+|E_d|-|E_{d-1}|\qquad(d\ge2),$$
--   $$\Delta_A(d)=\Delta_B(d)+\Delta_B(d-1)-|E_d|\qquad(d\ge1).$$
--
--   No validity assumption, bound on the dimension, or central-degree restriction is needed for these identities. The parameter $n-1$ in the definitions for $B$ is intentional. When $g$ is valid, [antipodal deletion and doubling](p2m:theorem/352ee9b8-1ff5-4b1c-b06e-a61918550bcc) show that the distinct values of $B$ form a valid $(n-1)$-tuple.
--
--   The cumulative recurrence retains a nonpositive correction and can therefore support an upper bound on the mission's complementary deficit budget without assuming monotonicity of $|E_d|$. No such budget, monotonicity theorem, or general degree-growth conclusion is asserted here. The formal statement indexes the residual as $E(d-1)=E_d$.

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open scoped Classical

theorem MinModulusMission.antipodal_sumset_cardinality_and_deficit_convolution
    (n N : ℕ) [NeZero N] (g : Fin n → ZMod N)
    (T : ZMod N) (hT : T ≠ 0) (hT2 : 2 • T = 0)
    (a b : Fin n) (ha : g a = 0) (hb : g b = T) :
    let C : ℕ → Finset (ZMod N) := fun d => Finset.univ.filter (fun x =>
      ∃ s : Multiset (Fin n), s.card = d ∧ (s.map g).sum = x)
    let D : ℕ → Finset (ZMod N) := fun d => Finset.univ.filter (fun y =>
      ∃ s : Multiset (Fin n), s.card = d ∧ (s.map (fun i => 2 • g i)).sum = y)
    let E : ℕ → Finset (ZMod N) := fun d =>
      (D (d+1)).filter (fun y => ∃ x ∈ C (d+1), 2 • x = y ∧ x+T ∈ C (d+1)) \ D d
    (∀ d : ℕ, (C (d+1)).card = (D (d+1)).card + (D d).card + (E d).card) ∧
    (∀ d : ℕ,
      ((C (d+2)).card : ℤ) - (C (d+1)).card - n.choose (d+2) =
        (((D (d+2)).card : ℤ) - (D (d+1)).card - (n-1).choose (d+2)) +
        (((D (d+1)).card : ℤ) - (D d).card - (n-1).choose (d+1)) +
        (E (d+1)).card - (E d).card) ∧
    (∀ d : ℕ,
      ((∑ j ∈ Finset.range (d+2), n.choose j : ℕ) : ℤ) - (C (d+1)).card =
        (((∑ j ∈ Finset.range (d+2), (n-1).choose j : ℕ) : ℤ) - (D (d+1)).card) +
        (((∑ j ∈ Finset.range (d+1), (n-1).choose j : ℕ) : ℤ) - (D d).card) -
        (E d).card) := by sorry
