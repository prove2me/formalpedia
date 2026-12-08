-- Prove2me | Theorems.hex_23.hex_82.Thm_ZeroCapacityChannels_fig_4_bound
-- name    : ZeroCapacityChannels.fig_4_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:35.707802+00:00
-- url     : https://prove2.me/theorems/2382e888-8d8f-5820-b016-7563dcfe4b0c
-- title:
--   Fig. 4 — half the private information is at most the assisted capacity, $\tfrac12P^{(1)}(\mathcal N)\le Q_A(\mathcal N)$
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$,
--   $$\tfrac12P^{(1)}(\mathcal N)\le Q_A(\mathcal N),$$
--   where $P^{(1)}(\mathcal N)=\max_{X,\rho_x}(I(X;B)-I(X;E))$ is the private information and $Q_A(\mathcal N)$ is the supremum of $Q(\mathcal N\otimes\mathcal S)$ over finite-dimensional symmetric channels $\mathcal S$ (in $\overline{\mathbb R}$).
--
--   Differences from the source:
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: max over input states / ensembles → real supremum (⨆) over density matrices / over finite ensembles of any alphabet size Fin k; reason: the values are bounded above by log₂|B| and the maxima are attained, so the numbers agree
--   - reading: Q_A(N) = Q(N × A) with A 'a symmetric channel of unbounded dimension (the strongest such channel)' → QA N := ⨆ over finite-dimensional symmetric channels S : Fin m → Fin n of Q(N ⊗ S), valued in EReal; reason: an unbounded-dimensional channel is not a finite-dimensional object; as the strongest symmetric channel A dominates every finite one and is their limit, so Q(N × A) is this supremum (Smith–Smolin–Winter); EReal makes the supremum the true least upper bound
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Fig. 4: ½P(1)(N) ≤ QA(N) (p. 14)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki

/-!
Smith, Yard, arXiv:0807.4935v2, Fig. 4 caption, p. 14 (PDF 14): "A straightforward proof of Eq. 3
uses the expression (17) `Q_A(N) = ½ max_{ρ^{XAC}} (I(X;B|C) − I(X;E|C))`. … The maximization
here is similar in form to Eq. 2, but is over a less constrained type of state. Therefore,
`½ P^(1)(N) ≤ Q_A(N)`."
-/

namespace ZeroCapacityChannels

/-- **Fig. 4, p. 14.** For every finite-dimensional channel `N`, half its private information
is at most its symmetric-side-channel assisted capacity: `½ P^(1)(N) ≤ Q_A(N)`, with `Q_A(N)` the
supremum of `Q(N ⊗ S)` over finite-dimensional symmetric channels `S` (in `EReal`). -/
theorem fig_4_bound {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) :
    ((P1 N / 2 : ℝ) : EReal) ≤ QA N := by sorry

end ZeroCapacityChannels
