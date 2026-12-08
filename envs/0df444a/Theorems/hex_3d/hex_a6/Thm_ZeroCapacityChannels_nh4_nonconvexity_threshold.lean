-- Prove2me | Theorems.hex_3d.hex_a6.Thm_ZeroCapacityChannels_nh4_nonconvexity_threshold
-- name    : ZeroCapacityChannels.nh4_nonconvexity_threshold
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:46:38.451622+00:00
-- url     : https://prove2.me/theorems/3da64049-179f-5b07-ad98-324618d73e8a
-- title:
--   Four-dimensional nonconvexity threshold for the printed $N_H^{(4)}$ — $c=\log_26$ and $Q(M_p)>0$ for $0<p<0.0041$
-- statement:
--   For the printed four-dimensional example, the environment of $N_H^{(4)}$ is six-dimensional (six Kraus matrices), so $c=\log_26$. For every $p$ with $0<p<0.0041$, the flagged mixture $M_p=pN_H^{(4)}\otimes|0\rangle\langle0|+(1-p)A_e^{(4)}\otimes|1\rangle\langle1|$ has positive quantum capacity, $Q(M_p)>0$.
--
--   **Source note** This is stated for the printed Kraus list. The constant $0.0041$ agrees with $\tfrac12(1-h(q))/(\log_26+\tfrac12(1-h(q)))\approx0.00411$. It rests on the four-dimensional example meeting the nonconvexity criteria, which appears false as printed (see `nh4_nonconvexity_criteria`).
--
--   Differences from the source:
--   - encoding: c = log₂|E| for the environment E of N_H → Real.logb 2 (Fintype.card N.ι), E the Kraus index of the given Kraus family; reason: the page's bound uses only that E is the environment of some dilation; the Kraus-built dilation is one, and the statement holds for every Kraus family
--   - encoding: M_p = p N_H ⊗ |0⟩⟨0| + (1 − p) A_e ⊗ |1⟩⟨1| (flag qubit tensored onto outputs of possibly different dimension) → flaggedMixture N (halfErasure a) p with output B ⊕ (C ⊕ |e⟩): the inl block is flag 0, the inr block flag 1; p ∈ unitInterval; reason: two orthogonal blocks are exactly X ⊗ |0⟩⟨0| + Y ⊗ |1⟩⟨1| embedded in a common space; same entropies
--   - encoding: A_e^(4) with input C ≃ A → halfErasure (Fin 2 × Fin 2) on the input type of NH4; reason: the paper's identification A ≃ C
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Four-dimensional nonconvexity threshold 0 < p < 0.0041 (SOM p. 6)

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
import Definitions.hex_4d.hex_88.Def_ZeroCapacityChannels_NH4
import Definitions.hex_81.hex_3a.Def_ZeroCapacityChannels_flaggedMixture

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 6 (PDF 20): "For the four-dimensional example of the
previous section, one has `c = log₂ 6` so the corresponding convex combination has a positive
capacity if `0 < p < 0.0041`."
-/

namespace ZeroCapacityChannels

/-- **Four-dimensional nonconvexity threshold (SOM p. 6)**, for the printed `N_H^(4)` (six Kraus
operators, so its environment has dimension 6 and `c = log₂ 6`): for every `p` with
`0 < p < 0.0041` the flagged mixture `M_p` of `N_H^(4)` and the 50% erasure channel `A_e^(4)`
has positive quantum capacity. -/
theorem nh4_nonconvexity_threshold :
    Real.logb 2 (Fintype.card NH4.ι) = Real.logb 2 6 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 0.0041 →
        0 < Q (flaggedMixture NH4 (halfErasure (Fin 2 × Fin 2)) p) := by sorry

end ZeroCapacityChannels
