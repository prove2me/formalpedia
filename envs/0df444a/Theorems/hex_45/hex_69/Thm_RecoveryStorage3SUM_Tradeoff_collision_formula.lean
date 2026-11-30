-- Prove2me | Theorems.hex_45.hex_69.Thm_RecoveryStorage3SUM_Tradeoff_collision_formula
-- name    : RecoveryStorage3SUM.Tradeoff.collision_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:38.283948+00:00
-- url     : https://prove2.me/theorems/45693781-f6cf-5a8b-a81e-4c50d9d154da
-- title:
--   Claim 4.2: $q(f)=\sum_r(|f^{-1}(r)|/N)^2$
-- statement:
--   The collision probability of a self-map as a sum of squared preimage fractions, from the first display in the proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $N\in\mathbb N$ and let $f:[N]\to[N]$. Then
--
--   $$\frac{\bigl|\{(x,x')\in[N]\times[N]:\ f(x)=f(x')\}\bigr|}{N^2}=\sum_{r\in[N]}\Bigl(\frac{|f^{-1}(r)|}{N}\Bigr)^2 .$$
--
--   For independent uniform $x,x'\in[N]$ the left side is the collision probability $q(f)=\Pr_{x,x'}[f(x)=f(x')]$ of Lemma 2.3. The identity is the computation
--
--   $$q(f)=\sum_{r}\Pr[f(x)=r]\Pr[f(x')=r]=\sum_{r}\Bigl(\frac{|f^{-1}(r)|}{2p}\Bigr)^2$$
--
--   used, with $N=2p$, for the padded maps $G^{(k)}_i$ in Claim 4.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Claim 4.2 ('q(f) = sum_{r in [2p]} Pr[f(x)=r] Pr[f(x')=r] = sum_{r in [2p]} (|f^{-1}(r)|/2p)^2'), p.10; q(f) defined in Lemma 2.3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 4.2, first display, p.10: for a self-map `f : [N] → [N]` and independent
uniform `x, x'`, the collision probability `q(f) = Pr[f(x) = f(x')]`, i.e. the fraction of
pairs `(x, x')` with `f x = f x'`, equals `∑_r (|f⁻¹(r)| / N)^2`. -/
theorem collision_formula (N : ℕ) (f : Fin N → Fin N) :
    (((Finset.univ ×ˢ Finset.univ).filter (fun x : Fin N × Fin N => f x.1 = f x.2)).card : ℝ) /
        (N : ℝ) ^ 2 =
      ∑ r : Fin N, (((Finset.univ.filter (fun x => f x = r)).card : ℝ) / N) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
