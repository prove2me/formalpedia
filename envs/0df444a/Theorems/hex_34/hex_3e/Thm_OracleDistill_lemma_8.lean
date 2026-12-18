-- Prove2me | Theorems.hex_34.hex_3e.Thm_OracleDistill_lemma_8
-- name    : OracleDistill.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:58.550237+00:00
-- url     : https://prove2.me/theorems/343e28b0-7c7f-5794-8c73-23a09ff63167
-- title:
--   Lemma 8 — repetition code turns weight-wP Pauli noise into weight-wP phase noise
-- statement:
--   (Noise conversion by repetition code; arXiv:2609.31596v1, Lemma 8, p. 34). Let `E` be a `k`-qubit weight-`w_P` noise channel. Then `Rec_rep^{⊗k} ∘ (E ⊗ I) ∘ Enc_rep^{⊗k} = E^Z` (B5), where `E ⊗ I` acts as `E` on the third qubit of each code block and identity on the rest, and `E^Z` is a weight-`w_P` phase-noise channel.
--
--   Differences from the source:
--   - encoding: E ⊗ I acts as E on the third qubit of each code block; "E^Z is a weight-w_P phase-noise channel" → a block is (Bool × Bool) × Bool with the third qubit on the right; the conclusion is ∃ E^Z with IsWeightPhaseNoise w_P E^Z and stage1 k E = E^Z; reason: Lean register layout; same statement
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 8, p. 34

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 8** (Noise conversion by repetition code; arXiv:2609.31596v1, Lemma 8, p. 34). Let `E`
be a `k`-qubit weight-`w_P` noise channel. Then `Rec_rep^{⊗k} ∘ (E ⊗ I) ∘ Enc_rep^{⊗k} = E^Z` (B5),
where `E ⊗ I` acts as `E` on the third qubit of each code block and identity on the rest, and `E^Z`
is a weight-`w_P` phase-noise channel. -/
theorem lemma_8 (k wP : ℕ) (E : Superop (Bits k) (Bits k)) (hE : IsWeightNoise wP E) :
    ∃ EZ : Superop (Bits k) (Bits k), IsWeightPhaseNoise wP EZ ∧ stage1 k E = EZ := by sorry

end OracleDistill
