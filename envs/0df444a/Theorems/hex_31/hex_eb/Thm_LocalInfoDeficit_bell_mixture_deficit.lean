-- Prove2me | Theorems.hex_31.hex_eb.Thm_LocalInfoDeficit_bell_mixture_deficit
-- name    : LocalInfoDeficit.bell_mixture_deficit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:34.634134+00:00
-- url     : https://prove2.me/theorems/31eb4a7c-f690-589c-b936-075e29f567cf
-- title:
--   Eq. (65) — $\Delta(\rho_{Bm})=1+H(p_1+p_2)-S(\rho_{Bm})$ for two-qubit Bell mixtures
-- statement:
--   Let $\rho_{Bm}=p_1P_{\phi^+}+p_2P_{\phi^-}+p_3P_{\psi^+}+p_4P_{\psi^-}$ be a Bell mixture of two qubits, Alice holding one and Bob the other. Then
--
--   $$
--   \Delta(\rho_{Bm})=1+H(p_{(1)}+p_{(2)})-S(\rho_{Bm}),
--   $$
--
--   where $p_{(1)},p_{(2)}$ are the two highest coefficients and $H$ is the binary entropy. $\Delta$ is the two-way deficit of Definition 4.
--
--   Differences from the source:
--   - encoding: p1, p2 'the two highest coefficients' → p i, p j for distinct indices i, j such that every other weight is at most both; reason: the paper relabels; ties are allowed, and h(p i + p j) is the same for every choice
--   - encoding: H(x) of one number → the binary entropy binEnt2 x; reason: notation
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section IX, eq. (65), p. 23

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_c6.hex_2f.Def_LocalInfoDeficit_Bell

open Matrix

namespace LocalInfoDeficit

/-- **Eq. (65)** (arXiv:quant-ph/0410090v1, Section IX, p. 23). For every two-qubit Bell mixture
`ρ_Bm = p₁P_{φ+} + p₂P_{φ−} + p₃P_{ψ+} + p₄P_{ψ−}` (63), Alice holding the first qubit and Bob
the second, `∆ = 1 + H(p₁ + p₂) − S(ρ_Bm)` (65), where `p₁, p₂` are the two highest coefficients and
`H` is the binary entropy (base 2).

"The two highest coefficients" are `p i, p j` for distinct `i, j` such that every other weight is at
most both (ties allowed). `∆` is the two-way deficit of Definition 4. -/
theorem bell_mixture_deficit (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i j : Fin 4) (hij : i ≠ j) (htop : ∀ k, k ≠ i → k ≠ j → p k ≤ p i ∧ p k ≤ p j) :
    deficit (d := qubitDim) (fun a : Fin 2 => a) (toTQ (bellMix p)) =
      1 + binEnt2 (p i + p j) - QAlgorithms.vnEntropy (toTQ (bellMix p)) := by sorry

end LocalInfoDeficit
