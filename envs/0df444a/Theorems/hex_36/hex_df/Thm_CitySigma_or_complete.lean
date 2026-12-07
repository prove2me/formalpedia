-- Prove2me | Theorems.hex_36.hex_df.Thm_CitySigma_or_complete
-- name    : CitySigma.or_complete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:06.617512+00:00
-- url     : https://prove2.me/theorems/36dfd5bc-2cb2-5ba6-8135-b1b30953d0bc
-- title:
--   OR composition (CDS94) is complete
-- statement:
--   If $S_1,S_2$ are complete and both simulators always output accepting transcripts, then the OR-composition `orSigma S₁ S₂` is complete (an honest prover holding a witness for either branch is always accepted) and its simulator always outputs accepting transcripts.
-- source:
--   Cramer, Damgård, Schoenmakers, Proofs of Partial Knowledge and Simplified Design of Witness Hiding Protocols, CRYPTO 1994, https://doi.org/10.1007/3-540-48658-5_19

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **OR composition is complete (CDS94).** If both protocols are complete and both
simulators always output accepting transcripts, the honest OR-prover holding a witness for
either branch is always accepted. -/
theorem or_complete {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (hc₁ : S₁.Complete) (hc₂ : S₂.Complete) (hs₁ : S₁.SimAccepts) (hs₂ : S₂.SimAccepts) :
    (orSigma S₁ S₂).Complete ∧ (orSigma S₁ S₂).SimAccepts := by sorry

end CitySigma
