-- Prove2me | Theorems.hex_10.hex_db.Thm_FermionicQC_eq_44_pauli
-- name    : FermionicQC.eq_44_pauli
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:52.196257+00:00
-- url     : https://prove2.me/theorems/10db61d7-fe26-570e-834e-08197bd40040
-- title:
--   Sec. 9, Eq. (44) (p. 17) — Eq. (44): the stabilizers (43) as Pauli operators
-- statement:
--   For $l\ge2$, $m=l^2$: $Z_k=-ic_{2kl+1}c_{2(k+2)l-2}=\sigma^x[kl]\,\sigma^x[(k+2)l-1]\prod_{s=kl+1}^{(k+2)l-2}\sigma^z[s]$ ($k\le l-2$) and $Y_{k,j}=-ic_{2kl+2j+3}c_{2kl+2j}=\sigma^y[kl+j]\sigma^y[kl+j+1]$ ($k\le l-1$, $j\le l-2$); under the cyclic relabelling $\sigma^x\mapsto\sigma^y\mapsto\sigma^z\mapsto\sigma^x$ the word of $Y_{k,j}$ becomes $\sigma^z[kl+j]\sigma^z[kl+j+1]$, a stabilizer of the Shor code for $l=3$. The word of $Z_k$ becomes $\sigma^y[kl]\,\sigma^y[(k+2)l-1]\prod_{s=kl+1}^{(k+2)l-2}\sigma^x[s]$: two $\sigma^y$ where the Shor code's stabilizer has $\sigma^x$.
--
--   Differences from the source:
--   - generalization: the relabelling remark is made for the l = 3 example → stated for every l ≥ 2; reason: the same one-line identity for every l
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 9, Eq. (44) (p. 17)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_32.hex_4a.Def_FermionicQC_MajoranaCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 9, Eq. (44) (p. 17).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 9, Eq. (44)** (p. 17). For `l ≥ 2`, `m = l²`: `Z_k = σ^x[kl] σ^x[(k+2)l-1] ∏_{s=kl+1}^{(k+2)l-2} σ^z[s]` and
`Y_{k,j} = σ^y[kl+j] σ^y[kl+j+1]`; under the cyclic relabelling `σ^x ↦ σ^y ↦ σ^z ↦ σ^x`, `Y_{k,j}` becomes the Shor-code
stabilizer `σ^z[kl+j] σ^z[kl+j+1]`; the word of `Z_k` becomes `σ^y[kl] σ^y[(k+2)l-1] ∏_{s=kl+1}^{(k+2)l-2} σ^x[s]`,
which has two `σ^y` where the Shor code's stabilizer has `σ^x`. -/
theorem eq_44_pauli (l : ℕ) (hl : 2 ≤ l) :
    (∀ k : ℕ, k + 2 ≤ l → shorZ l k = pauliString (fun s : Fin (l * l) =>
      if s.val = k * l ∨ s.val = (k + 2) * l - 1 then pauliX
      else if k * l + 1 ≤ s.val ∧ s.val ≤ (k + 2) * l - 2 then pauliZ else 1)) ∧
    (∀ k j : ℕ, k < l → j + 2 ≤ l → shorY l k j = pauliString (fun s : Fin (l * l) =>
      if s.val = k * l + j ∨ s.val = k * l + j + 1 then pauliY else 1)) ∧
    ∀ k j : ℕ, k < l → j + 2 ≤ l →
      shorY l k j = pauliWord (fun s : Fin (l * l) => if s.val = k * l + j ∨ s.val = k * l + j + 1 then 2 else 0) ∧
      pauliWord (fun s : Fin (l * l) => cycLabel (if s.val = k * l + j ∨ s.val = k * l + j + 1 then 2 else 0)) =
        pauliString (fun s : Fin (l * l) => if s.val = k * l + j ∨ s.val = k * l + j + 1 then pauliZ else 1) ∧
    ∀ k : ℕ, k + 2 ≤ l →
      shorZ l k = pauliWord (fun s : Fin (l * l) =>
        if s.val = k * l ∨ s.val = (k + 2) * l - 1 then 1
        else if k * l + 1 ≤ s.val ∧ s.val ≤ (k + 2) * l - 2 then 3 else 0) ∧
      pauliWord (fun s : Fin (l * l) => cycLabel
        (if s.val = k * l ∨ s.val = (k + 2) * l - 1 then 1
          else if k * l + 1 ≤ s.val ∧ s.val ≤ (k + 2) * l - 2 then 3 else 0)) =
        pauliString (fun s : Fin (l * l) =>
          if s.val = k * l ∨ s.val = (k + 2) * l - 1 then pauliY
          else if k * l + 1 ≤ s.val ∧ s.val ≤ (k + 2) * l - 2 then pauliX else 1) := by sorry

end FermionicQC
