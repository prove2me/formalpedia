-- Prove2me | Theorems.hex_0a.hex_a1.Thm_CityOneMore_blind_rsa_correct
-- name    : CityOneMore.blind_rsa_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:17.474283+00:00
-- url     : https://prove2.me/theorems/0aa1db99-ff52-5e7f-945d-a906304dde73
-- title:
--   Correctness of Chaum's blind signature
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$ (the public map; for RSA, $f(x)=x^e$). For all $h,r\in G$, unblinding the signer's reply to the blinded message $h\cdot f(r)$ gives the full-domain-hash signature on $h$, and it verifies:
--   $$f^{-1}(h\cdot f(r))\cdot r^{-1}=f^{-1}(h),\qquad f\big(f^{-1}(h\cdot f(r))\cdot r^{-1}\big)=h.$$
-- source:
--   D. Chaum, Blind Signatures for Untraceable Payments, CRYPTO 1982, https://doi.org/10.1007/978-1-4757-0602-4_18; M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002 (description of the blind RSA protocol)

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **Correctness of Chaum's blind signature (Chaum 1982; BNPS).** Unblinding the
signer's reply `f⁻¹(H(M) * f r)` gives the FDH signature `f⁻¹(H(M))`, which verifies. -/
theorem blind_rsa_correct {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (f : G ≃* G) (h r : G) :
    chaumUnblind (f.symm (chaumBlind f h r)) r = f.symm h ∧
      f (chaumUnblind (f.symm (chaumBlind f h r)) r) = h := by
  sorry
end CityOneMore
