-- Prove2me | Theorems.hex_48.hex_ae.Thm_OracleDistill_corollary_8_1
-- name    : OracleDistill.corollary_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:19.528158+00:00
-- url     : https://prove2.me/theorems/48aeea7e-3611-5fa9-85da-b62a750a3b7f
-- title:
--   Corollary 8.1 — stage 1 gadget: adversarial noisy oracle → phase-noisy oracle, one query
-- statement:
--   (Stage 1 for noisy Boolean oracle; arXiv:2609.31596v1, Corollary 8.1, p. 34). Let `Õ_f` be a weight-`w_P` noisy Boolean oracle. Encode the `n` index qubits with the repetition code and leave the response register unencoded. Then `Rec_rep^{⊗n} ∘ (Õ_f ⊗ I) ∘ Enc_rep^{⊗n} = Õ^Z_f` (B11), where `Õ_f ⊗ I` acts as `Õ_f` on the third qubit of each index code block and on the response register, and identity on the rest, and `Õ^Z_f` is a weight-`w_P` phase-noisy Boolean oracle.
--
--   Differences from the source:
--   - encoding: Õ_f a weight-w_P noisy Boolean oracle; Õ^Z_f a weight-w_P phase-noisy Boolean oracle → Õ_f = (E ⊗ I_response) ∘ O_f with IsWeightNoise w_P E; conclusion ∃ E^Z with IsWeightPhaseNoise w_P E^Z and Õ^Z_f = (E^Z ⊗ I) ∘ O_f; reason: Eq. (11) and Sec. IV A define the noisy oracles this way
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 8.1, p. 34

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 8.1** (Stage 1 for noisy Boolean oracle; arXiv:2609.31596v1, Corollary 8.1, p. 34).
Let `Õ_f` be a weight-`w_P` noisy Boolean oracle. Encode the `n` index qubits with the repetition
code and leave the response register unencoded. Then
`Rec_rep^{⊗n} ∘ (Õ_f ⊗ I) ∘ Enc_rep^{⊗n} = Õ^Z_f` (B11), where `Õ_f ⊗ I` acts as `Õ_f` on the third
qubit of each index code block and on the response register, and identity on the rest, and `Õ^Z_f`
is a weight-`w_P` phase-noisy Boolean oracle. -/
theorem corollary_8_1 (n m wP : ℕ) (E : Superop (Bits n) (Bits n)) (hE : IsWeightNoise wP E)
    (f : Bits n → Bits m) :
    ∃ EZ : Superop (Bits n) (Bits n), IsWeightPhaseNoise wP EZ ∧
      stage1Idx n m (idxNoisyOracle E f) = idxNoisyOracle EZ f := by sorry

end OracleDistill
