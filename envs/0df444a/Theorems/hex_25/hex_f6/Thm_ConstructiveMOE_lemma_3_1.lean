-- Prove2me | Theorems.hex_25.hex_f6.Thm_ConstructiveMOE_lemma_3_1
-- name    : ConstructiveMOE.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:51.752724+00:00
-- url     : https://prove2.me/theorems/25f61094-b1a2-5e8f-9fd0-1f6d02478c6d
-- title:
--   Lemma 3.1 — moment matching $\tau_d(T_A^{2m})=\tau_{\mathrm{free}}(T_{A,\mathrm{free}}^{2m})\le\|T_{A,\mathrm{free}}^{2m}\|\le3^{2m}$
-- statement:
--   Section 3 parameters: $k=2^s$ with $s\ge1$, an integer $m\ge1$, $M=(16k^2)^{4m}$, $G=SL_2(\mathbb Z/M\mathbb Z)$, $d=|G|$. Let $A$ be a $k\times k$ hermitian matrix with $\|A\|_{hs}=1$. Then for $T_A$ of (3.7) and $T_{A,\mathrm{free}}$ of (2.7) on $\ell^2(F_k)$,
--   $$\tau_d(T_A^{2m})=\tau_{\mathrm{free}}(T_{A,\mathrm{free}}^{2m})\le\|T_{A,\mathrm{free}}^{2m}\|\le3^{2m}.$$
--
--   Differences from the source:
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - encoding: $\tau_{\mathrm{free}}(T_{A,\mathrm{free}}^{2m})\le\|T_{A,\mathrm{free}}^{2m}\|$ between real numbers → the inequality in $\mathbb C$ with its partial order ($z\le w$ iff $\operatorname{Re}z\le\operatorname{Re}w$ and $\operatorname{Im}z=\operatorname{Im}w$); reason: $\tau_{\mathrm{free}}$ is complex-valued in Lean; the order also records that the value is real, which the source uses implicitly
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Lemma 3.1, p. 7

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_eb.hex_d6.Def_ConstructiveMOE_Channel
import Definitions.hex_89.hex_79.Def_ConstructiveMOE_FreeHaar
import Definitions.hex_6b.hex_f6.Def_ConstructiveMOE_TA

open Matrix
open scoped ComplexOrder

namespace ConstructiveMOE

/-- **Lemma 3.1** (moment matching), Shou–Gorshkov, arXiv:2609.23946v2, p. 7. Section 3 parameters:
`k = 2^s` with `s ≥ 1`, an integer `m ≥ 1`, `M = (16k²)^{4m}`, `G = SL₂(Z/MZ)`. Let `A` be a `k × k`
hermitian matrix with `‖A‖_hs = 1`. Then for `T_A` of (3.7) and `T_{A,free}` of (2.7),
`τ_d(T_A^{2m}) = τ_free(T_{A,free}^{2m}) ≤ ‖T_{A,free}^{2m}‖ ≤ 3^{2m}` (3.9). The middle inequality is
stated in `ℂ` with its partial order (`z ≤ w` iff `re z ≤ re w` and `im z = im w`): the vacuum value
is real and at most the operator norm. -/
theorem lemma_3_1 (k m : ℕ) [NeZero k] (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hA1 : hsNorm A = 1) :
    ntr (TA k m A ^ (2 * m)) = tauFree (TAfree A ^ (2 * m)) ∧
    tauFree (TAfree A ^ (2 * m)) ≤ ((‖TAfree A ^ (2 * m)‖ : ℝ) : ℂ) ∧
    ‖TAfree A ^ (2 * m)‖ ≤ 3 ^ (2 * m) := by sorry

end ConstructiveMOE
