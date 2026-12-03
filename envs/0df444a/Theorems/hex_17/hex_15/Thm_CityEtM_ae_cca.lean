-- Prove2me | Theorems.hex_17.hex_15.Thm_CityEtM_ae_cca
-- name    : CityEtM.ae_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T19:35:36.895851+00:00
-- url     : https://prove2.me/theorems/1715de3c-e97d-5496-8cd5-1668d2d1df00
-- title:
--   IND-CPA and INT-CTXT imply IND-CCA
-- statement:
--   For every symmetric encryption scheme, budgets $q_E,q_D$ and IND-CCA adversary $A$: $\mathrm{Adv}^{\mathrm{cca}}(A)\le\mathrm{Adv}^{\mathrm{cpa}}(\mathrm{cpaOfCca}(A))+2\,\mathrm{Adv}^{\mathrm{int}}(\mathrm{intOfCca}(A))$.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

namespace CityEtM

/-- **IND-CPA and INT-CTXT imply IND-CCA** (Bellare–Namprempre 2000). For every symmetric
encryption scheme `Sc`, all budgets `qE`, `qD` and every IND-CCA adversary `A`,
`advCCA ≤ advCPA (cpaOfCca A) + 2 · advINT (intOfCca A)` with the two fixed reductions. -/
theorem ae_cca (Sc : SE) (qE qD : ℕ)
    (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool) :
    advCCA Sc qE qD A ≤
      advCPA Sc qE (cpaOfCca Sc A) + 2 * advINT Sc qE qD (intOfCca Sc A) := by sorry

end CityEtM
