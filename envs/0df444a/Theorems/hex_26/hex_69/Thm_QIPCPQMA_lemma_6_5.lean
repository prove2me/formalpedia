-- Prove2me | Theorems.hex_26.hex_69.Thm_QIPCPQMA_lemma_6_5
-- name    : QIPCPQMA.lemma_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:22.531382+00:00
-- url     : https://prove2.me/theorems/2669c29b-f32e-5d1a-92a0-afa59d4ad566
-- title:
--   Lemma 6.5 — decoding a codeword with few flips keeps its logical value
-- statement:
--   In the setting of Section 3, for every $p\in\mathbb F_2^M$ with $|p|<\eta_Wd_{q,W}$ and every $v\in\mathbb F_2^{B_W}$,
--
--   $$KE_W\,D_W(p+E_Wv)=KE_Wv.$$
--
--   This is the step that lets a verifier read the logical value of a noisy measurement record through the classical decoder.
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: |p| < η_W d_{q,W} → the comparison in [0, ∞] (BelowEtaD), true for every p when d_{q,W} = ∞; reason: d_{q,W} may be infinite; for finite d_{q,W} it is the printed inequality
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 26, PDF 29, Lemma 6.5

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 6.5 (p. 26, PDF 29). In the setting of Section 3, for every
`p ∈ 𝔽₂^M` with `|p| < η_W d_{q,W}` and every `v ∈ 𝔽₂^{B_W}`,
`K E_W D_W(p + E_W v) = K E_W v`. -/
theorem lemma_6_5 (C : CodeSetup) (W : PauliBasis) (p : F2Vec C.M)
    (hp : BelowEtaD (C.η W) (C.dW W) (hw p)) (v : F2Vec (C.BW W)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) = C.K W *ᵥ (C.E W *ᵥ v) := by sorry

end QIPCPQMA
