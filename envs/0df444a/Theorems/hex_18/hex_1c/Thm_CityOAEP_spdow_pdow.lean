-- Prove2me | Theorems.hex_18.hex_1c.Thm_CityOAEP_spdow_pdow
-- name    : CityOAEP.spdow_pdow
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.313899+00:00
-- url     : https://prove2.me/theorems/181c511e-1222-5a4c-8b54-643241651d8e
-- title:
--   Set partial-domain one-wayness implies partial-domain one-wayness
-- statement:
--   Let $F$ be any trapdoor-permutation family on $S\times T$ with $S,T$ finite and $S$ nonempty. For every list size $L$ and every inverter $I$ that outputs a list of candidates for the $S$-part,
--   $$\mathrm{Adv}^{\mathrm{s\text{-}pd\text{-}ow}}_L(I)\le L\cdot\mathrm{Adv}^{\mathrm{pd\text{-}ow}}(\mathsf{pickRed}_L(I)),$$
--   where $\mathsf{pickRed}_L(I)$ runs $I$ and outputs the $i$-th of the first $L$ entries of its list for a uniform $i\in\{0,\dots,L-1\}$.
-- source:
--   E. Fujisaki, T. Okamoto, D. Pointcheval, J. Stern, RSA-OAEP is secure under the RSA assumption, CRYPTO 2001 / J. Cryptology 17(2), 2004, https://eprint.iacr.org/2000/061 (remark following the definition of set partial-domain one-wayness: $\mathrm{Succ}^{\mathrm{pd\text{-}ow}}\ge\mathrm{Succ}^{\mathrm{s\text{-}pd\text{-}ow}}/\ell$)

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **Set partial-domain one-wayness implies partial-domain one-wayness** (FOPS01, remark
after the definition of s-PD-OW). For every trapdoor permutation on `S × T`, list size `L`
and list-inverter `I`, `Adv^{s-pd-ow}_L(I) ≤ L · Adv^{pd-ow}(pickRed L I)`. -/
theorem spdow_pdow {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [Inhabited S]
    (F : TDP (S × T)) (L : ℕ) (I : Inv F.PK (S × T) (List S)) :
    advSPDOW F L I ≤ L * advPDOW F (pickRed L I) := by
  sorry

end CityOAEP
