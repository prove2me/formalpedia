-- Prove2me | Theorems.hex_2c.hex_c7.Thm_ZeroCapacityChannels_superactivation_four_level
-- name    : ZeroCapacityChannels.superactivation_four_level
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:35.337453+00:00
-- url     : https://prove2.me/theorems/2cc78c6c-95d0-5f13-985d-b71b5121334a
-- title:
--   Main result — superactivation: a four-level private Horodecki channel and the 50% erasure channel, each of zero capacity, have $Q(N_H\otimes A_e)>0.01$
-- statement:
--   There is a private Horodecki channel $N_H$ acting on a four-level system: input $\mathbb C^4$, finite output, PPT Choi matrix and $P(N_H)>0$. Let $A_e$ be the 50% erasure channel with a four-level input, a symmetric channel. Then:
--   - $Q(N_H)=0$ and $Q(A_e)=0$;
--   - the parallel combination has $Q(N_H\otimes A_e)>0.01$;
--   - in particular $Q(N_H\otimes A_e)>Q(N_H)+Q(A_e)$, so the quantum capacity is not additive.
--
--   Differences from the source:
--   - reading: 'there is a private Horodecki channel acting on a four-level system … a small symmetric channel – a 50% erasure channel Ae with a four-level input' → ∃ m, ∃ N : QChannel (Fin 4) (Fin m), IsPrivateHorodecki N; A_e = halfErasure (Fin 4) with IsSymmetricChannel as a clause; reason: four-level system = four-dimensional input; the output dimension is not given and is existentially quantified (finite)
--   - reading: 'two quantum channels, each with a transmission capacity of zero' (abstract, p. 4: 'pairs of zero-capacity channels … This shows the quantum capacity is not additive') → explicit clauses Q N = 0, Q A_e = 0 and Q N + Q A_e < Q (N ⊗ A_e); reason: zero capacity of N_H and A_e is the point of the result; stated as conclusions, not assumed
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Main result: superactivation with a four-level private Horodecki channel (p. 6)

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
Smith, Yard, arXiv:0807.4935v2, p. 6 (PDF 6): "In particular, there is a private Horodecki channel
acting on a four-level system (19). This channel gives positive quantum capacity when combined
with a small symmetric channel – a 50% erasure channel `A_e` with a four-level input which half of
the time delivers the input state to the output, otherwise telling the receiver that an erasure
has occurred. We show (20) that the parallel combination of these channels has a quantum capacity
greater than 0.01."; p. 4: "there are pairs of zero-capacity channels which, used together, have
a positive quantum capacity (Fig. 3). This shows the quantum capacity is not additive".
-/

namespace ZeroCapacityChannels

/-- **Main result (p. 6): superactivation.** There is a private Horodecki channel `N_H` acting on
a four-level system (input `Fin 4`, some finite output `Fin m`; PPT Choi matrix and `P(N_H) > 0`)
such that, with the 50% erasure channel `A_e` with four-level input (a symmetric channel),
`Q(N_H) = 0`, `Q(A_e) = 0` and `Q(N_H ⊗ A_e) > 0.01`; in particular
`Q(N_H ⊗ A_e) > Q(N_H) + Q(A_e)`. -/
theorem superactivation_four_level :
    ∃ (m : ℕ) (N : WildeQIT.QChannel (Fin 4) (Fin m)),
      IsPrivateHorodecki N ∧ IsSymmetricChannel (halfErasure (Fin 4)) ∧
        Q N = 0 ∧ Q (halfErasure (Fin 4)) = 0 ∧
        (0.01 : ℝ) < Q (tensorChannel N (halfErasure (Fin 4))) ∧
        Q N + Q (halfErasure (Fin 4)) < Q (tensorChannel N (halfErasure (Fin 4))) := by sorry

end ZeroCapacityChannels
