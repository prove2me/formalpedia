-- Prove2me | Theorems.hex_3c.hex_db.Thm_CityEtM_etm_cpa
-- name    : CityEtM.etm_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T19:35:36.341829+00:00
-- url     : https://prove2.me/theorems/3cdb3c6c-2c77-5774-96d7-1e85fdb602ab
-- title:
--   Encrypt-then-MAC preserves IND-CPA
-- statement:
--   For every encryption scheme, MAC, budget $q_E$ and IND-CPA adversary $A$ against Encrypt-then-MAC: $\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{EtM}}(A)=\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{Sc}}(\mathrm{cpaRed}(A))$.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

namespace CityEtM

/-- **Encrypt-then-MAC preserves IND-CPA** (Bellare–Namprempre 2000). For every symmetric
encryption scheme `Sc`, every MAC `Mac` on its ciphertexts, every encryption budget `qE` and
every IND-CPA adversary `A` against `EtM Sc Mac`, the advantage of `A` equals the IND-CPA
advantage against `Sc` of the fixed reduction `cpaRed Sc Mac A`. -/
theorem etm_cpa (Sc : SE) (Mac : MAC Sc.C) (qE : ℕ)
    (A : OAdv ((EtM Sc Mac).M × (EtM Sc Mac).M) (Option (EtM Sc Mac).C) Bool) :
    advCPA (EtM Sc Mac) qE A = advCPA Sc qE (cpaRed Sc Mac A) := by sorry

end CityEtM
