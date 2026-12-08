-- Prove2me | Theorems.hex_24.hex_8e.Thm_WangWildeExactCost_bosonic_identity_cost
-- name    : WangWildeExactCost.bosonic_identity_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:40.014799+00:00
-- url     : https://prove2.me/theorems/248efe09-82e0-5d89-8bc5-abcf2ac7c0b2
-- title:
--   Sec. VI.A — the single-mode bosonic identity channel has $E_\kappa=E^{(p)}_{\rm PPT}=E_{\rm PPT}=+\infty$
-- statement:
--   For the single-mode bosonic identity channel $\mathrm{id}$ on $\ell^2(\mathbb N)$ (Fock basis): $E_\kappa(\mathrm{id})=+\infty$, and its exact parallel and sequential entanglement costs are infinite, $E^{(p)}_{\rm PPT}(\mathrm{id})=E_{\rm PPT}(\mathrm{id})=+\infty$.
--
--   Differences from the source:
--   - generalization: 'the exact entanglement cost of the bosonic identity channel is also infinite' → E_κ(id) = ⊤ together with both exact costs (parallel and sequential) = ⊤; reason: E_κ = ∞ is the step of the source's argument (Q_Θ ≤ E_κ) and both costs are the paper's exact costs (Theorems 17, 19)
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Sec. VI.A, bosonic identity channel (p. 22), p. 22

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Sec. VI.A, bosonic identity channel** (arXiv:1809.09592v2, p. 22). The single-mode bosonic
identity channel on `ℓ²(ℕ)` has infinite κ-entanglement and infinite exact parallel and sequential
entanglement cost. -/
theorem bosonic_identity_cost :
    kappaChannel (fun X : Op ℕ => X) = ⊤ ∧ parCost (fun X : Op ℕ => X) = ⊤ ∧
      seqCost (fun X : Op ℕ => X) = ⊤ := by sorry

end WangWildeExactCost
