-- Prove2me | Theorems.hex_20.hex_0c.Thm_CityOneMore_oprf_oblivious
-- name    : CityOneMore.oprf_oblivious
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:17.731265+00:00
-- url     : https://prove2.me/theorems/200cb4c3-091a-582a-80bd-a9d1628d10ac
-- title:
--   Correctness and perfect obliviousness of 2HashDH blinding
-- statement:
--   Let $G$ be a group of prime order $p$ and $\varphi$ an automorphism of $G$ (the server's map $u\mapsto u^k$). (i) For every $h\in G$ and every unit $r\in\mathbb Z_p^\times$, unblinding the server's reply to $h^r$ gives $\varphi(h)$: $\varphi(h^{r})^{r^{-1}}=\varphi(h)$. (ii) For all $h,h'\ne1$, the blinded messages $h^r$ and $h'^r$ are identically distributed for uniform $r\in\mathbb Z_p^\times$; so the client's message is independent of its input.
-- source:
--   S. Jarecki, A. Kiayias, H. Krawczyk, Round-Optimal Password-Protected Secret Sharing and T-PAKE in the Password-Only Model, ASIACRYPT 2014, https://eprint.iacr.org/2014/650 (the 2HashDH protocol, blinding $a=H_1(x)^r$)

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **Correctness and perfect obliviousness of 2HashDH blinding (JKK14).** In a group of
prime order `p`, for a client exponent `r` uniform in `(ZMod p)ˣ`: (i) unblinding the
server's reply `φ(h ^ r)` with `r⁻¹` gives `φ h`; (ii) the blinded message `h ^ r` has the
same distribution for all hash values `h, h' ≠ 1`, so it is independent of the input. -/
theorem oprf_oblivious {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : ℕ) [Fact p.Prime] (hG : Fintype.card G = p) (φ : G ≃* G) :
    (∀ (h : G) (r : (ZMod p)ˣ),
        φ (h ^ (r : ZMod p).val) ^ ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val = φ h) ∧
      ∀ (h h' : G), h ≠ 1 → h' ≠ 1 → ∀ E : G → Prop,
        prob (fun r : (ZMod p)ˣ => E (h ^ (r : ZMod p).val)) =
          prob (fun r : (ZMod p)ˣ => E (h' ^ (r : ZMod p).val)) := by
  sorry
end CityOneMore
