-- Prove2me | Theorems.hex_07.hex_14.Thm_syracuse_primitive_word_residual_after_modular_returns
-- name    : syracuse_primitive_word_residual_after_modular_returns
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:58:48.27915+00:00
-- url     : https://prove2.me/theorems/0714131a-6f2d-5e4b-b7c4-9b8d7068aee9
-- title:
--   Nondivisibility for primitive Syracuse words satisfying all cyclic and modular return bounds
-- statement:
--   Let $w$ be a primitive word of positive integers of length $p$ and sum $H$. Thus no rotation by $i$ with $0<i<p$ fixes $w$. Define
--   $$
--    C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^a C(v),
--    \qquad D=2^H-3^p,\qquad F=6{,}148{,}849{,}664.
--   $$
--   Write $h$ for the number of entries of $w$ that are at least two and $\Lambda=H\log 2-p\log 3$, using natural logarithms. Assume $D>0$ and $C(v)\ge FD$ for every rotation $v$ of $w$.
--
--   Suppose there are positive integers $a,b$ with
--   $$
--   p=111202a+79335b,\qquad H=176251a+125743b.
--   $$
--   Assume the bounds
--   $$
--    h\ge44,\qquad p\,3^h<5^h,\qquad F\Lambda<h,\qquad \Lambda<2/3.
--   $$
--   For each rotation $v$ let $d(v)$ count the indices $0\le i<p$ for which
--   $$
--    v_i\ne\left\lfloor\frac{(i+1)H}{p}\right\rfloor-
--             \left\lfloor\frac{iH}{p}\right\rfloor .
--   $$
--   Suppose also that $25d(v)^2>36p$ for every rotation.
--
--   In addition, compare the word with each of its own rotations.
--   Put $e_i=w_{i\bmod p}$, $q=\lfloor\log_2 p\rfloor$ and
--   $$
--    M=\begin{cases}
--    q+25 & p<2^{23},\\
--    q+43 & 2^{23}\le p<2^{39},\\
--    177+76q & p\ge2^{39}.
--    \end{cases}
--   $$
--   Let $c=117/200$, $G_0=0$ and $G_{n+1}=1+(1+c)G_n$.
--   For any lag $t$, define
--   $$
--    d_t=\#\{0\le i<p:e_{i+t}\ne e_i\},\qquad
--    E_t=\sum_{0\le i<p}\max(0,e_{i+t}-e_i).
--   $$
--   For every $0<t<p$, write $r=\min(t,p-t)$. Assume
--   $$
--    p\le G_{d_t}(M+\min(cr,E_t)),\qquad d_t\ge4,\qquad E_t\ge9,
--    \qquad r\le48\Longrightarrow d_t\ge17.
--   $$
--   For the same lag write $\rho(j)=\min((jt)\bmod p,p-((jt)\bmod p))$.
--   For every $k>0$ with $b=\rho(k)>0$ and $0\le N\le p$ with
--   $N\le\rho(j)$ for all $0<j<k$, assume
--   $$
--    N+1\le G_{d_t+1}(M+\min(cb,E_b)).
--   $$
--   Prove $D\nmid C(w)$.
--
--   The letter conditions use only the word and its clocks.
--   They are the integral specialization of the
--   [rotation and denominator bounds](https://prove2.me/theorems/29f98248-5bcb-57f4-bd77-632ebd0d8f88).
--   The formal statement uses $117G_n=200((317/200)^n-1)$ to clear the denominators.
-- source:
--   Original reduction of the primitive word problem https://prove2.me/theorems/452dcd1c-158c-559b-95fc-34b75d427dc4 using the proved rotation bounds https://prove2.me/theorems/29f98248-5bcb-57f4-bd77-632ebd0d8f88. Statement syracuse_primitive_word_residual_after_modular_returns (capacity/assemble_returns.py, lines 11–36, revision 58ff108ab559672172b67396ccbf0934c9c8e73a).

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_after_modular_returns (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
      5^(w.filter (fun a => 2 ≤ a)).length)
    (hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      (w.filter (fun a => 2 ≤ a)).length)
    (hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2)
    (hreturns : ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E')))) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
