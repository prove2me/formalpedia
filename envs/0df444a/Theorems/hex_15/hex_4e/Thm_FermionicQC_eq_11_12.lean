-- Prove2me | Theorems.hex_15.hex_4e.Thm_FermionicQC_eq_11_12
-- name    : FermionicQC.eq_11_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:16.595256+00:00
-- url     : https://prove2.me/theorems/154ec6f4-c379-54b4-a968-921d85de38cd
-- title:
--   Sec. 4, Eqs. (11)-(12) (pp. 7-8) — Eqs. (11)-(12): W and the implementation of (I, Y)
-- statement:
--   On $m+1$ qubits $0,\dots,m$ ($m=k+1\ge1$): $W=\Lambda(\tilde\sigma^x)[m-1,0,m]\cdots\Lambda(\tilde\sigma^x)[1,0,m]$ maps $|n_0,\dots,n_m\rangle\mapsto|n_0+\dots+n_{m-1},n_1,\dots,n_{m-1},n_1+\dots+n_m\rangle$ (11); $W=V^{-1}[m,1,\dots,m-1]\,V$ with $V=V[0,\dots,m-1]$; and for every operator $X$ on $m-1$ qubits $W^{-1}\Lambda(\tilde X)[0,m,1,\dots,m-1]W=V^{-1}\Lambda(X)[0,1,\dots,m-1]V=U\otimes I_B$ with $U=P_0+\tilde XP_1$ (the identity on $H_0$, $\tilde X$ on $H_1$; this is $(I,Y)$ when $\tilde X=(Y,Y)$) (12). Since the last operator acts as the identity on qubit $m$, the ancilla is unaffected whatever its state.
--
--   Differences from the source:
--   - encoding: U = (I, Y) with X̃ = (Y, Y) → U = evenProj + X̃ · oddProj on the first m qubits; reason: the identity on H_0 and X̃|_{H_1} = Y (under the identification by σ^x[0]) on H_1
--   - encoding: m ≥ 1 qubits, X on m − 1 qubits → m = k + 1 with X : Op k; reason: indexing
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, Eqs. (11)-(12) (pp. 7-8)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, Eqs. (11)-(12) (pp. 7-8).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, Eqs. (11)-(12)** (pp. 7-8). On `m + 1` qubits `0, …, m` (`m = k + 1`, qubit `m` an ancilla),
`W = Λ(σ̃^x)[m-1,0,m] ⋯ Λ(σ̃^x)[1,0,m]` maps `|n_0, …, n_m⟩ ↦ |n_0+⋯+n_{m-1}, n_1, …, n_{m-1}, n_1+⋯+n_m⟩` (11),
`W = V⁻¹[m,1,…,m-1] V` with `V = V[0,…,m-1]`, and for every `X` on `m - 1` qubits
`W⁻¹ Λ(X̃)[0,m,1,…,m-1] W = V⁻¹ Λ(X)[0,1,…,m-1] V = U ⊗ I_B`, `U = (I, Y)`: the identity on `H_0` and `X̃` on `H_1`
(Eq. (12)); the ancilla is not affected whatever its state. -/
theorem eq_11_12 (k : ℕ) (X : Op k) :
    (∀ n : Qubits (k + 2), wOp k *ᵥ Pi.single n 1 = Pi.single (fun i : Fin (k + 2) =>
        if i = 0 then ∑ l : Fin (k + 1), n l.castSucc
        else if i = Fin.last (k + 1) then ∑ l : Fin (k + 1), n l.succ
        else n i) 1) ∧
    wOp k = qubitApply (vOp k)⁻¹ (fun i : Fin (k + 1) => if i = 0 then Fin.last (k + 1) else i.castSucc) *
      qubitApply (vOp k) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) ∧
    (wOp k)⁻¹ * qubitApply (ctrl (tildeOp X))
        (fun i : Fin (k + 2) => if i = 0 then 0 else if i = 1 then Fin.last (k + 1)
          else ⟨i.val - 1, by omega⟩) * wOp k =
      (qubitApply (vOp k) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)))⁻¹ *
        qubitApply (ctrl X) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) *
        qubitApply (vOp k) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) ∧
    (qubitApply (vOp k) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)))⁻¹ *
        qubitApply (ctrl X) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) *
        qubitApply (vOp k) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) =
      qubitApply (evenProj (k + 1) + tildeOp X * oddProj (k + 1)) (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) := by sorry

end FermionicQC
