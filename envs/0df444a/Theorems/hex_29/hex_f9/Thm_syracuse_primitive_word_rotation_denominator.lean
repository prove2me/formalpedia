-- Prove2me | Theorems.hex_29.hex_f9.Thm_syracuse_primitive_word_rotation_denominator
-- name    : syracuse_primitive_word_rotation_denominator
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:47:41.414926+00:00
-- url     : https://prove2.me/theorems/29f98248-5bcb-57f4-bd77-632ebd0d8f88
-- title:
--   Reduced denominators, cyclic distances and modular returns of primitive Syracuse words
-- statement:
--   Let $w$ be a primitive word of positive integers of length $p$ and sum $H$.
--   Primitivity means that none of the rotations by $0<t<p$ fixes the word.
--   Write $e_i=w_{i\bmod p}$ with indices starting at zero, and define
--   $$
--    C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v).
--   $$
--   Assume $D=2^H-3^p>0$. Write $K=D/\gcd(D,C(w))$ for the denominator
--   of $C(w)/D$ in lowest terms. Put $q=\lfloor\log_2 p\rfloor$ and
--   $$
--    B=\lceil\log_2 K\rceil+
--    \begin{cases}
--    q+25 & p<2^{23},\\
--    q+43 & 2^{23}\le p<2^{39},\\
--    177+76q & p\ge 2^{39}.
--    \end{cases}
--   $$
--   For $0<t<p$ write
--   $$
--    d_t=\#\{0\le i<p:e_{i+t}\ne e_i\},\qquad
--    E_t=\sum_{0\le i<p}\max(0,e_{i+t}-e_i),\qquad
--    r=\min(t,p-t).
--   $$
--   Set $c=117/200$, $G_0=0$ and $G_{n+1}=1+(1+c)G_n$.
--
--   Prove all of the following for every $0<t<p$.
--
--   1. The full circle satisfies $p\le G_{d_t}(B+\min(cr,E_t))$.
--   2. If $100B\le p$ then $d_t\ge4$.
--   3. If $D\mid C(w)$ and $p\ge190537$, then $d_t\ge4$, $E_t\ge9$,
--      and $r\le48$ implies $d_t\ge17$.
--   4. Write $\rho(j)=\min((jt)\bmod p,p-((jt)\bmod p))$.
--      For $k>0$ with $b=\rho(k)>0$, let $0\le N\le p$ satisfy
--      $\rho(j)\ge N$ for every $0<j<k$. Then
--      $$
--          N+1\le G_{d_t+1}\big(B+\min(cb,E_b)\big).
--      $$
--
--   The last inequality uses the number of disagreements at the original
--   lag even when the return lag $b$ has more disagreements.
--   The formal statement clears denominators using
--   $117G_n=200((317/200)^n-1)$.
-- source:
--   Original theorem on rotation distances for Syracuse words, syracuse_primitive_word_rotation_denominator (Lag/Records/Returns.lean, lines 45–76, revision 0dbde34321c79dabfb14fdca1d021e5bcf98328e). The motivating nondivisibility problem is https://prove2.me/theorems/452dcd1c-158c-559b-95fc-34b75d427dc4. The uniform two-logarithm bound is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_rotation_denominator (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum) :
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E'))) := by sorry
