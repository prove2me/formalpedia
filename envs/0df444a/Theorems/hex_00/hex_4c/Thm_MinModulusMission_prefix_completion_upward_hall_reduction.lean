-- Prove2me | Theorems.hex_00.hex_4c.Thm_MinModulusMission_prefix_completion_upward_hall_reduction
-- name    : MinModulusMission.prefix_completion_upward_hall_reduction
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T14:35:30.727077+00:00
-- url     : https://prove2.me/theorems/004cf826-7c7b-4c64-8c1c-743f46d4ca76
-- title:
--   Upward-family Hall reduction for anchored coin completions
-- statement:
--   Fix a tuple $g_1,\dots,g_n$ in $\mathbb Z/N\mathbb Z$, an anchor $q$, and an integer $d>0$. Put $b_i=g_i-g_q$, let $A$ be the nonanchor indices, and let $B$ be their full subset-sum cube. Let $C_j$ be all sums of exactly $j$ entries of $b$, repetitions allowed.
--
--   The sources are $L=\{S\subseteq A:0<|S|<d\}$. For each source define its outside-cube completion neighborhood
--   $$E_d(S)=\bigl(\sigma_b(S)+C_{d-|S|}\bigr)\setminus B.$$
--   Suppose Hall's inequality $|F|\le|\bigcup_{S\in F}E_d(S)|$ holds for every family $F\subseteq L$ that is upward-closed within $L$. Then all sources have distinct representatives in their completion neighborhoods, and
--   $$|C_d\setminus B|+1\ge\sum_{j=0}^{d-1}\binom{n-1}{j}.$$
--
--   This is a conditional reduction. The upward-family Hall hypothesis is NOT proved here. Validity and oddness are unnecessary for the reduction itself. For an odd valid tuple, proving that hypothesis at the central degrees would supply the outside-cube form of the existing CR1 target. No full min-modulus bound is asserted.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.prefix_completion_upward_hall_reduction (n N : ℕ) [NeZero N] (g : Fin n → ZMod N) (q : Fin n)
    (d : ℕ) (hd : 0<d) :
    let b := fun i => g i-g q
    let A := (Finset.univ : Finset (Fin n)).erase q
    let B := A.powerset.image (fun S => ∑ i∈S,b i)
    let C := fun j => (Finset.univ : Finset (ZMod N)).filter
      (fun x => ∃ t : Multiset (Fin n),t.card=j ∧ (t.map b).sum=x)
    let L := A.powerset.filter (fun S => S.Nonempty ∧ S.card<d)
    let E := fun S : Finset (Fin n) => (Finset.univ : Finset (ZMod N)).filter
      (fun x => x∉B ∧ ∃ t : Multiset (Fin n),
        t.card=d-S.card ∧ (∑ i∈S,b i)+(t.map b).sum=x)
    (∀ F⊆L,(∀ S∈F,∀ T∈L,S⊆T → T∈F) → F.card≤(F.biUnion E).card) →
      (∃ f : L → ZMod N,Function.Injective f ∧ ∀ S,f S∈E S.val) ∧
      (∑ j∈Finset.range d,(n-1).choose j)≤(C d\B).card+1 := by sorry
