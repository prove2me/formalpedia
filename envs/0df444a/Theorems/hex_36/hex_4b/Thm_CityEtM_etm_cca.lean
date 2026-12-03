-- Prove2me | Theorems.hex_36.hex_4b.Thm_CityEtM_etm_cca
-- name    : CityEtM.etm_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T19:35:35.417385+00:00
-- url     : https://prove2.me/theorems/364b54de-7fc7-5a3d-a9b9-2522eb5e3b52
-- title:
--   Encrypt-then-MAC is IND-CCA secure
-- statement:
--   If the encryption scheme is perfectly correct and honest tags verify, then for all budgets $q_E,q_D$ and every IND-CCA adversary $A$ against Encrypt-then-MAC: $\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{EtM}}(A)\le\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{Sc}}(\mathrm{cpaRed}(\mathrm{cpaOfCca}(A)))+2q_D\,\mathrm{Adv}^{\mathrm{suf}}_{\mathrm{Mac}}(\mathrm{intRed}(\mathrm{intOfCca}(A)))$.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

namespace CityEtM

/-- **Encrypt-then-MAC is IND-CCA secure** (Bellare–Namprempre 2000). Let `Sc` be a
perfectly correct encryption scheme and `Mac` a MAC whose honest tags verify. For all
budgets `qE`, `qD` and every IND-CCA adversary `A` against `EtM Sc Mac`,
`advCCA ≤ advCPA(Sc, R₁ A) + 2 qD · advSUF(Mac, R₂ A)` for the fixed composed reductions
`R₁ = cpaRed ∘ cpaOfCca` and `R₂ = intRed ∘ intOfCca`. -/
theorem etm_cca (Sc : SE) (Mac : MAC Sc.C) (qE qD : ℕ)
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true)
    (A : OAdv (((EtM Sc Mac).M × (EtM Sc Mac).M) ⊕ (EtM Sc Mac).C)
      (Option (EtM Sc Mac).C ⊕ Option (EtM Sc Mac).M) Bool) :
    advCCA (EtM Sc Mac) qE qD A ≤
      advCPA Sc qE (cpaRed Sc Mac (cpaOfCca (EtM Sc Mac) A)) +
        2 * qD * advSUF Mac (intRed Sc Mac qE qD (intOfCca (EtM Sc Mac) A)) := by sorry

end CityEtM
