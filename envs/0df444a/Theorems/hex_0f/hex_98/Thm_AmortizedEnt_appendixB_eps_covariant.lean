-- Prove2me | Theorems.hex_0f.hex_98.Thm_AmortizedEnt_appendixB_eps_covariant
-- name    : AmortizedEnt.appendixB_eps_covariant
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:58.183395+00:00
-- url     : https://prove2.me/theorems/0f984cac-7675-5864-b714-3868409a7850
-- title:
--   Appendix B — $\varepsilon$-covariant channels (one-design) are $(\varepsilon,\mathcal N(\Phi))$-approximately teleportation-simulable
-- statement:
--   Let $G$ be a finite group with unitary representations $U^g$ on $A$ (a one-design) and $V^g$ on $B$, $\varepsilon\in[0,1]$, and $\mathcal N:A\to B$ a channel that is $\varepsilon$-covariant, $\frac12\|\mathcal N-\mathcal N_G\|_\diamond\le\varepsilon$. Then $\mathcal N$ is $(\varepsilon,\mathcal N(\Phi))$-approximately teleportation-simulable, with $\mathcal N(\Phi)$ the Choi state of $\mathcal N$.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - encoding: the twirled channel N_G → a channel NG with NG(X) = N_G(X) for every operator X; reason: the twirl of a channel is a channel; the hypothesis names it
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Appendix B (PDF 31), epsilon-covariant channels are approximately teleportation-simulable, p. 31 (PDF p. 31)

import Mathlib
import Definitions.hex_27.hex_0c.Def_AmortizedEnt_Twirl
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Appendix B consequence** (arXiv:1707.07721v3, p. 31). A channel that is `ε`-covariant with
respect to `{(U^g, V^g)}_g` (Definition 27: `½‖N − N_G‖_⋄ ≤ ε`, `ε ∈ [0, 1]`), with `{U^g}` a
one-design, is `(ε, N(Φ))`-approximately teleportation-simulable, `N(Φ)` its Choi state. The
twirled channel `N_G` is given as a channel `NG` agreeing with the twirl on every operator. -/
theorem appendixB_eps_covariant {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G →* Matrix.unitaryGroup A ℂ) (V : G →* Matrix.unitaryGroup B ℂ) (hU : IsOneDesign U)
    (N NG : WildeQIT.QChannel A B) (hNG : ∀ X, NG.apply X = twirlMap N U V X)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcov : halfDiamondDist N NG ≤ ε) :
    IsApproxTeleSimulable N (choiState N) ε := by sorry

end AmortizedEnt
