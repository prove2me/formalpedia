-- Prove2me | Theorems.hex_17.hex_2d.Thm_CityCS_cs_real
-- name    : CityCS.cs_real
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T20:30:30.277846+00:00
-- url     : https://prove2.me/theorems/172d9f99-7edc-5931-8878-8722f946e14b
-- title:
--   Cramer–Shoup: real-tuple step
-- statement:
--   Let $|G|$ be prime. For every budget $q_D$, bit $b$ and IND-CCA2 adversary $A$: the CCA game with bit $b$ and the DDH simulation with bit $b$ on a Diffie–Hellman tuple $(g^w,g^r,g^{wr})$ output 1 with probabilities that differ by at most $2q_D/|G|$.
-- source:
--   Cramer, Shoup, A Practical Public Key Cryptosystem Provably Secure against Adaptive Chosen Ciphertext Attack, CRYPTO 1998, https://eprint.iacr.org/1998/006

import Mathlib
import Definitions.hex_a2.hex_e4.Def_CityCS

namespace CityCS

/-- **Real-tuple step.** Let `|G|` be prime. For every decryption budget `qD`, bit `b` and
IND-CCA2 adversary `A` against `CS g HK H`, the CCA game with challenge bit `b` and the DDH
simulation `ddhSimOut` with bit `b` on a Diffie–Hellman tuple `(g^w, g^r, g^(wr))`
(uniform `w, r` and uniform simulation coins `ρ = (ω, x, z₁, z₂, k)`) output `1` with
probabilities that differ by at most `2 qD / |G|`. -/
theorem cs_real {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (HK : Type)
    [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (hG : (Fintype.card G).Prime) (b : Bool) :
    |prob (fun w => ccaOut (CS g HK H) qD A b w = true) -
      prob (fun p : (A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK) × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 b (pw g p.2.1) (pw g p.2.2) (pw g (p.2.1 * p.2.2)) = true)|
      ≤ 2 * qD / Fintype.card G := by sorry

end CityCS
