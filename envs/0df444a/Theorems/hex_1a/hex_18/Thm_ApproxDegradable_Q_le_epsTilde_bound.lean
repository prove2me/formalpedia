-- Prove2me | Theorems.hex_1a.hex_18.Thm_ApproxDegradable_Q_le_epsTilde_bound
-- name    : ApproxDegradable.Q_le_epsTilde_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:27.908937+00:00
-- url     : https://prove2.me/theorems/1a180881-de9b-5617-963f-2024af4dfa90
-- title:
--   Unnumbered display, p. 19: $Q(\Phi)\le2\tilde\varepsilon_\Phi\log|B|+2(2+\tilde\varepsilon_\Phi)h(\frac{\tilde\varepsilon_\Phi}{2+\tilde\varepsilon_\Phi})$
-- statement:
--   For an arbitrary channel $\Phi:S(A)\to S(B)$,
--   $$Q(\Phi)\le2\tilde\varepsilon_\Phi\log|B|+2(2+\tilde\varepsilon_\Phi)h\Big(\frac{\tilde\varepsilon_\Phi}{2+\tilde\varepsilon_\Phi}\Big),$$
--   where $\tilde\varepsilon_\Phi=\inf\{\|\Phi-\Xi\|_\diamond:\Xi\text{ anti-degradable}\}$. Logarithms base 2.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: log base 2; H(ρ) = −tr ρ log ρ; h(α) = −α log α − (1−α) log(1−α) on [0, 1] → ZeroCapacityChannels.vnEntropy (bits, continuous functional calculus) and ApproxDegradable.binEnt (the same formula with Real.logb 2); reason: the same functions on density operators and on [0, 1]; every argument of binEnt lies in [0, 1]
--   - encoding: Q(Φ) = lim_k Q⁽¹⁾(Φ^{⊗k})/k (1) and P(Φ) = lim_k P⁽¹⁾(Φ^{⊗k})/k (4), Φ^{⊗k} dilated by V^{⊗k} → the published ZeroCapacityChannels.Q and .P: sup_{k ≥ 1} Q⁽¹⁾(N^{⊗k})/k and sup_{k ≥ 1} P⁽¹⁾(N^{⊗k})/k, N^{⊗k} = tensorPow N k with Kraus operators K_{f(1)} ⊗ … ⊗ K_{f(k)}; reason: Q⁽¹⁾(Φ^{⊗k}) and P⁽¹⁾(Φ^{⊗k}) are superadditive in k and bounded by k log|B|, so by Fekete's lemma the limit exists and equals the supremum
--   - encoding: quantum systems are (nonzero) finite-dimensional Hilbert spaces → [Nonempty a] for the input index type; reason: excludes only the zero-dimensional input space, on which there is no state and the infimum is degenerate (junk value 0)
--   - encoding: ε̃_Φ = inf over anti-degradable Ξ = Θ∘Ξc (p. 19) → epsTilde, a real infimum over anti-degradable Kraus channels; reason: nonempty (replacement channels are anti-degradable) and bounded below by 0 for a nonempty input, so the real infimum is the infimum
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Unnumbered display, p. 19 (quantum capacity bound via the close-anti-degradability parameter), p. 19 (PDF 19)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable
import Definitions.hex_16.hex_03.Def_ApproxDegradable_epsParams

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

/-- **Unnumbered display, p. 19** (quantum capacity bound via the close-anti-degradability
parameter), arXiv:1412.0980v3: for every channel `Φ : S(A) → S(B)`,
`Q(Φ) ≤ 2 ε̃_Φ log|B| + 2(2 + ε̃_Φ) h(ε̃_Φ/(2 + ε̃_Φ))`, `ε̃_Φ` the infimum of `‖Φ − Ξ‖⋄` over
anti-degradable `Ξ`. Logarithms base 2. -/
theorem Q_le_epsTilde_bound {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] (N : QChannel a b) :
    Q N ≤ 2 * epsTilde N * Real.logb 2 (Fintype.card b : ℝ) +
      2 * (2 + epsTilde N) * binEnt (epsTilde N / (2 + epsTilde N)) := by sorry

end ApproxDegradable
