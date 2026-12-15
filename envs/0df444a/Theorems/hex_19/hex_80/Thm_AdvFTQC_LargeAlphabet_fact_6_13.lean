-- Prove2me | Theorems.hex_19.hex_80.Thm_AdvFTQC_LargeAlphabet_fact_6_13
-- name    : AdvFTQC.LargeAlphabet.fact_6_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:39.207943+00:00
-- url     : https://prove2.me/theorems/198018cc-a2f9-549a-9a8a-4c43217da40b
-- title:
--   Fact 6.13 — $CX^a$ from one $CCX^{+1}$, two $X_*$ gates and a $|0\rangle$ ancilla; $CCX^a$ from two $CCX^{+1}$, one $CCX^{-1}$, two $X_*$ gates and two $|0\rangle$ ancillas
-- statement:
--   For every $a\in\mathbb F_q$:
--   1. the gate $CX^a$ can be implemented using one ancilla qudit initialized to $|0\rangle$ along with one $CCX^{+1}$ gate and two $X_*$ gates;
--   2. the gate $CCX^a$ can be implemented using two ancilla qudits initialized to $|0\rangle$ along with two $CCX^{+1}$ gates, one $CCX^{-1}$ gate, and two $X_*$ gates.
--
--   **Formalization Note** Item 1 works on the qudits $0,1$ (control, target) and the ancilla $2$; Item 2 on $0,1,2$ (controls, target) and the ancillas $3,4$. "Implemented" is: some sequence consisting of exactly the listed gates (in some order and placement; `List.Perm` with the listed multiset) maps $\rho\otimes|0\rangle\langle0|$ to $CX^a\rho(CX^a)^\dagger\otimes|0\rangle\langle0|$ (resp. $\rho\otimes|00\rangle\langle00|$ to $CCX^a\rho(CCX^a)^\dagger\otimes|00\rangle\langle00|$) for every operator $\rho$; `gateSeqSup` applies the first gate of the list first.
--
--   Differences from the source:
--   - reading: CX^a (resp. CCX^a) can be implemented using ancilla qudits initialized to |0⟩ along with the listed gates → a sequence of exactly the listed gates maps ρ ⊗ |0…0⟩⟨0…0| to (gate)ρ(gate)† ⊗ |0…0⟩⟨0…0| for every operator ρ; reason: 'implemented' read as exact on all inputs with the ancillas returned to |0⟩, as in the proof on p. 70
--   - encoding: two CCX^{+1} gates and one CCX^{−1} gate → the list is a permutation of [ccx 1, ccx 1, ccx (−1), X^{b₁}, X^{b₂}]; reason: a multiset of gates; this stays correct in characteristic 2, where +1 = −1
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Fact 6.13, p. 70

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Fact 6.13** (arXiv:2608.16857v2, p. 70). For every `a ∈ F_q`:
1. the gate `CX^a` can be implemented using one ancilla qudit initialized to `|0⟩` along with one
   `CCX^{+1}` gate and two `X*` gates: on the qudits `0, 1` (data, control then target) and `2`
   (ancilla), some sequence of exactly these three gates maps `ρ ⊗ |0⟩⟨0|` to
   `CX^a ρ (CX^a)† ⊗ |0⟩⟨0|` for every operator `ρ`;
2. the gate `CCX^a` can be implemented using two ancilla qudits initialized to `|0⟩` along with two
   `CCX^{+1}` gates, one `CCX^{−1}` gate and two `X*` gates: on the qudits `0, 1, 2` (data) and
   `3, 4` (ancillas), some sequence of exactly these five gates maps `ρ ⊗ |00⟩⟨00|` to
   `CCX^a ρ (CCX^a)† ⊗ |00⟩⟨00|`. -/
theorem fact_6_13 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (∃ gs : List (Gate F (Fin 3) Empty),
      (∃ (e : Fin 3 ↪ Fin 3) (v₁ v₂ : Fin 3) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e, Gate.pauliX b₁ v₁, Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 2),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCX a) (gateCX a)ᴴ ρ)) ∧
    (∃ gs : List (Gate F (Fin 5) Empty),
      (∃ (e₁ e₂ e₃ : Fin 3 ↪ Fin 5) (v₁ v₂ : Fin 5) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e₁, Gate.ccx 1 e₂, Gate.ccx (-1) e₃, Gate.pauliX b₁ v₁,
          Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 3),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCCX a) (gateCCX a)ᴴ ρ)) := by sorry

end AdvFTQC.LargeAlphabet
