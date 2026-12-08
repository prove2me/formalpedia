-- Prove2me | Theorems.hex_10.hex_f2.Thm_CatalyticQEC_lemma_4_1
-- name    : CatalyticQEC.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:25.564469+00:00
-- url     : https://prove2.me/theorems/10f279ac-f0af-5163-858d-24a47cf69c6c
-- title:
--   Lemma 4.1 (corrected: CQEC encoder type k → n + c qubits) — catalyst reduction for N^{⊗m}
-- statement:
--   Let $(E,D)$ be an $[[n,k;c]]$ CQEC code for a channel $N$ with Kraus operators $K$ ($E$ an isometry from $k$ qubits into $n$ channel and $c$ catalyst qubits, $D$ CPTP, $D\circ(N\otimes\mathrm{id}^{\otimes c})\circ\hat E=\mathrm{id}^{\otimes k}$), with $k\ge c$. Then for every $m\ge0$ there are an isometry $E_m$ and a CPTP map $D_m$ such that $D_m\circ(N^{\otimes m}\otimes\mathrm{id}^{\otimes c})\circ\hat E_m=\mathrm{id}^{\otimes m(k-c)}\otimes\mathrm{id}^{\otimes c}$ (the $m(k-c)$ data qubits in $m$ blocks of $k-c$, the $j$-th block of channel qubits used by the $j$-th copy of $N$).
--
--   Differences from the source:
--   - correction: CQEC encoder E : L^{⊗k} ⊗ L^{⊗c} → L^{⊗n} (p. 19) → E : k qubits → n channel qubits ⊗ c catalyst qubits (IsCQECCode); reason: typo copied from the EAQEC definition: (39) composes E with N ⊗ id^{⊗c} on n + c qubits and returns k qubits, and Figure 5 feeds k − c data and c catalyst qubits in and n + c out
--   - reading: "If (39) is satisfied" (with id^{⊗k−c}) → hypothesis c ≤ k; reason: the standing assumption of (39) and of the net rate (k − c)/n
--   - encoding: a channel N and N^{⊗m} → N = krausMap K for a Kraus family K (IsKrausTP), N^{⊗m} = krausMap (krausPow K m); reason: every CPTP map has a finite Kraus representation; same channels
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, Lemma 4.1, p. 20

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Lemma 4.1 (p. 20).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Lemma 4.1** (p. 20). If `(E, D)` is an `[[n, k; c]]` CQEC code for the channel `N` (Kraus operators `K`)
with `k ≥ c`, then for every `m ≥ 0` there is a CQEC code `(E_m, D_m)` for `N^{⊗m}` sending `m(k - c)` data
qubits and returning the `c` catalyst qubits: `D_m ∘ (N^{⊗m} ⊗ id^{⊗c}) ∘ Ê_m = id^{⊗m(k-c)} ⊗ id^{⊗c}`.
(Block `j` of the channel register is the `j`-th use of `N`; block `j` of the data register holds `k - c`
qubits.) -/
theorem lemma_4_1 {n k c r : ℕ} (hck : c ≤ k) (K : Fin r → Op (Fin n)) (hK : IsKrausTP K)
    (E : Matrix (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)) ℂ)
    (D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)))
    (hcode : IsCQECCode (krausMap K) E D) (m : ℕ) :
    ∃ (Em : Matrix ((Fin m → Bits (Fin n)) × Bits (Fin c))
        ((Fin m → Bits (Fin (k - c))) × Bits (Fin c)) ℂ)
      (Dm : Superop ((Fin m → Bits (Fin n)) × Bits (Fin c))
        ((Fin m → Bits (Fin (k - c))) × Bits (Fin c))),
      IsIsometry Em ∧ IsCPTP Dm ∧
      ∀ ρ, Dm (tensorId (Bits (Fin c)) (krausMap (krausPow K m)) (conjMap Em ρ)) = ρ := by sorry

end CatalyticQEC
