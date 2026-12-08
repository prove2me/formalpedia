-- Prove2me | Theorems.hex_27.hex_84.Thm_ApproxDegradable_theorem_3_8
-- name    : ApproxDegradable.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:10.000234+00:00
-- url     : https://prove2.me/theorems/278435f7-a49e-5537-89ea-eaeca3f8c896
-- title:
--   Theorem 3.8 (Properties of $\varepsilon$-anti-degradable channels): $Q(\Phi)\le P(\Phi)\le\frac\varepsilon2\log(|B|-1)+\varepsilon\log|B|+h(\frac\varepsilon2)+\dots$
-- statement:
--   Let $\Phi:S(A)\to S(B)$ (Stinespring dilation with environment $E$) be $\varepsilon$-anti-degradable: $\|\Phi-\Xi\circ\Phi^c\|_\diamond\le\varepsilon$ for a channel $\Xi:S(E)\to S(B)$, with $\varepsilon\le2$. Then
--   $$Q(\Phi)\le P(\Phi)\le\frac\varepsilon2\log(|B|-1)+\varepsilon\log|B|+h\Big(\frac\varepsilon2\Big)+\Big(1+\frac\varepsilon2\Big)h\Big(\frac\varepsilon{2+\varepsilon}\Big).$$
--   Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: ε with h(ε/2) occurring, h defined on [0, 1] (ε ≥ 0 implicit) → hypothesis ε ≤ 2; ε ≥ 0 follows from the diamond-norm hypothesis; reason: h(ε/2) is defined only for ε ≤ 2, and channel distances are at most 2, so every channel is ε-anti-degradable for some ε ∈ [0, 2]; every printed instance is kept
--   - generalization: log(|B| − 1), undefined for |B| = 1 → Real.logb 2 (|B| − 1) = 0 at |B| = 1; reason: the Lean statement also covers |B| = 1 (where P = 0) and specializes to the printed statement for |B| ≥ 2
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Theorem 3.8, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

open Classical in
/-- **Theorem 3.8** (Properties of ε-anti-degradable channels), arXiv:1412.0980v3, p. 11. If
`Φ : S(A) → S(B)` (dilation with environment `E`) is `ε`-anti-degradable,
`‖Φ − Ξ ∘ Φc‖⋄ ≤ ε` for a channel `Ξ : S(E) → S(B)`, `ε ≤ 2`, then
`Q(Φ) ≤ P(Φ) ≤ (ε/2) log(|B|−1) + ε log|B| + h(ε/2) + (1 + ε/2) h(ε/(2+ε))`. Logarithms base 2. -/
theorem theorem_3_8 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (Ξ : QChannel N.ι b) (ε : ℝ) (hε2 : ε ≤ 2)
    (hanti : diamondNorm N (compChannel Ξ (complChannel N)) ≤ ε) :
    Q N ≤ P N ∧
      P N ≤ ε / 2 * Real.logb 2 ((Fintype.card b : ℝ) - 1) + ε * Real.logb 2 (Fintype.card b : ℝ) +
        binEnt (ε / 2) + (1 + ε / 2) * binEnt (ε / (2 + ε)) := by sorry

end ApproxDegradable
