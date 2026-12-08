-- Prove2me | Theorems.hex_41.hex_de.Thm_ZeroCapacityChannels_mp_tensor_coherent_information
-- name    : ZeroCapacityChannels.mp_tensor_coherent_information
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:48.236498+00:00
-- url     : https://prove2.me/theorems/41dec8a0-9c11-5ff9-aea8-90ec32ddd440
-- title:
--   Coherent information of $M_p\otimes M_p$ — four-term decomposition, $I_c(A_e\otimes A_e,\cdot)=0$, symmetric-state reduction, $-2c\le I_c(N_H\otimes N_H,\cdot)\le0$
-- statement:
--   Let $N_H:A\to B$ be a private Horodecki channel with environment $E$, $c=\log_2|E|$. Let $A_e$ be the 50% erasure channel on the same input $A\simeq C$, $0\le p\le1$, and $M_p=pN_H\otimes|0\rangle\langle0|+(1-p)A_e\otimes|1\rangle\langle1|$. For every state $\rho$ on $A\otimes C$:
--   1. $I_c(M_p\otimes M_p,\rho)=p^2I_c(N_H\otimes N_H,\rho)+p(1-p)I_c(N_H\otimes A_e,\rho)+p(1-p)I_c(A_e\otimes N_H,\rho)+(1-p)^2I_c(A_e\otimes A_e,\rho)$;
--   2. $I_c(A_e\otimes A_e,\rho)=0$;
--   3. if $\rho$ is symmetric under interchanging $A$ and $C$, then $I_c(M_p\otimes M_p,\rho)=2p(1-p)I_c(N_H\otimes A_e,\rho)+p^2I_c(N_H\otimes N_H,\rho)$;
--   4. $-2c\le I_c(N_H\otimes N_H,\rho)\le0$, so the second term lies between $-2p^2c$ and $0$.
--
--   Differences from the source:
--   - encoding: M_p = p N_H ⊗ |0⟩⟨0| + (1 − p) A_e ⊗ |1⟩⟨1| (flag qubit tensored onto outputs of possibly different dimension) → flaggedMixture N (halfErasure a) p with output B ⊕ (C ⊕ |e⟩): the inl block is flag 0, the inr block flag 1; p ∈ unitInterval; reason: two orthogonal blocks are exactly X ⊗ |0⟩⟨0| + Y ⊗ |1⟩⟨1| embedded in a common space; same entropies
--   - encoding: the input A of N_H and the input C of A_e have the same dimension; 'identifying A ≃ C' → N_H and A_e = halfErasure a share the input index type a; reason: any two spaces of equal dimension are identified by a basis choice, as the page does
--   - encoding: c = log₂|E| for the environment E of N_H → Real.logb 2 (Fintype.card N.ι), E the Kraus index of the given Kraus family; reason: the page's bound uses only that E is the environment of some dilation; the Kraus-built dilation is one, and the statement holds for every Kraus family
--   - encoding: 'it is lower bounded by −2p²c' (for the term p² Ic(N_H ⊗ N_H, ρ^{AC})) → −2c ≤ Ic(N_H ⊗ N_H, ρ), for every state ρ; reason: multiplying by p² ≥ 0 gives the page's bound; the page's reason (H(E1E2) ≤ 2 log₂|E|) holds for every state
--   - reading: 'The second term can never be greater than zero because Q(N_H) = 0' → Ic(N_H ⊗ N_H, ρ) ≤ 0 for every state ρ; reason: the page's claim, stated for every state rather than only ρ^{AC}; Q(N_H) = 0 is a proof obligation from the PPT property, not a hypothesis
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Coherent information of Mp ⊗ Mp (SOM pp. 5-6)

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
import Definitions.hex_81.hex_3a.Def_ZeroCapacityChannels_flaggedMixture

/-!
Smith, Yard, arXiv:0807.4935v2, SOM pp. 5–6 (PDF 19–20): "On any input state `ρ`, we have
`Ic(M_p ⊗ M_p, ρ) = p² Ic(N_H ⊗ N_H, ρ) + p(1 − p) Ic(N_H ⊗ A_e, ρ) + p(1 − p) Ic(A_e ⊗ N_H, ρ)
+ (1 − p)² Ic(A_e ⊗ A_e, ρ)`. Since `A_e ⊗ A_e` is a symmetric channel, the last term is always
zero. Choosing the state `ρ = ρ^{AC}`, which was assumed to be symmetric, we find that
`Ic(M_p ⊗ M_p, ρ^{AC}) = 2p(1 − p) Ic(N_H ⊗ A_e, ρ^{AC}) + p² Ic(N_H ⊗ N_H, ρ^{AC})`. … The
second term can never be greater than zero because `Q(N_H) = 0`, although it is lower bounded by
`−2p²c`, where `c = log₂ |E|`. Here `c` is finite because `|E|` is finite when the input and
output of `N_H` have finite dimension."
-/

namespace ZeroCapacityChannels

/-- **Coherent information of `M_p ⊗ M_p` (SOM pp. 5–6).** Let `N_H : A → B` be a private
Horodecki channel with environment `E` (its Kraus index, `c = log₂ |E|`), `A_e` the 50% erasure
channel on the same input `A`, `p ∈ [0,1]` and `M_p = p N_H ⊗ |0⟩⟨0| + (1 − p) A_e ⊗ |1⟩⟨1|`.
For every state `ρ` on `A ⊗ A`:
1. `Ic(M_p ⊗ M_p, ρ) = p² Ic(N_H ⊗ N_H, ρ) + p(1−p) Ic(N_H ⊗ A_e, ρ) + p(1−p) Ic(A_e ⊗ N_H, ρ)
   + (1−p)² Ic(A_e ⊗ A_e, ρ)`;
2. `Ic(A_e ⊗ A_e, ρ) = 0`;
3. if `ρ` is symmetric under interchanging the two factors,
   `Ic(M_p ⊗ M_p, ρ) = 2p(1−p) Ic(N_H ⊗ A_e, ρ) + p² Ic(N_H ⊗ N_H, ρ)`;
4. `−2c ≤ Ic(N_H ⊗ N_H, ρ) ≤ 0` (so `−2p²c ≤ p² Ic(N_H ⊗ N_H, ρ) ≤ 0`). -/
theorem mp_tensor_coherent_information {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : WildeQIT.QChannel a b) (hN : IsPrivateHorodecki N) (p : unitInterval) :
    (∀ ρ : Matrix (a × a) (a × a) ℂ, IsDensity ρ →
      coherentInfo (tensorChannel (flaggedMixture N (halfErasure a) p)
          (flaggedMixture N (halfErasure a) p)) ρ =
        (p : ℝ) ^ 2 * coherentInfo (tensorChannel N N) ρ +
          (p : ℝ) * (1 - p) * coherentInfo (tensorChannel N (halfErasure a)) ρ +
          (p : ℝ) * (1 - p) * coherentInfo (tensorChannel (halfErasure a) N) ρ +
          (1 - (p : ℝ)) ^ 2 * coherentInfo (tensorChannel (halfErasure a) (halfErasure a)) ρ) ∧
    (∀ ρ : Matrix (a × a) (a × a) ℂ, IsDensity ρ →
      coherentInfo (tensorChannel (halfErasure a) (halfErasure a)) ρ = 0) ∧
    (∀ ρ : Matrix (a × a) (a × a) ℂ, IsDensity ρ → IsSwapSymmetric ρ →
      coherentInfo (tensorChannel (flaggedMixture N (halfErasure a) p)
          (flaggedMixture N (halfErasure a) p)) ρ =
        2 * (p : ℝ) * (1 - p) * coherentInfo (tensorChannel N (halfErasure a)) ρ +
          (p : ℝ) ^ 2 * coherentInfo (tensorChannel N N) ρ) ∧
    (∀ ρ : Matrix (a × a) (a × a) ℂ, IsDensity ρ →
      -2 * Real.logb 2 (Fintype.card N.ι) ≤ coherentInfo (tensorChannel N N) ρ ∧
        coherentInfo (tensorChannel N N) ρ ≤ 0) := by sorry

end ZeroCapacityChannels
