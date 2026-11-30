-- Prove2me | Theorems.hex_38.hex_66.Thm_ScalablePassiveQRAM_Device_device_counts
-- name    : ScalablePassiveQRAM.Device.device_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:04.62723+00:00
-- url     : https://prove2.me/theorems/3866468e-c58c-59f4-9972-e6d82a9cbe2f
-- title:
--   Schedule length, qubit count, locality, degree and term count
-- statement:
--   Structural counts of the passive QRAM Hamiltonian for $n\ge 1$ (Theorem 1 (i)–(ii) and the counts (12), (37)–(39)):
--
--   1. the schedule has length $L=2n^2+4n+3$;
--   2. the device has exactly $51\cdot 2^n-18n-36$ physical qubits (ports, carriers, switch slices and memory);
--   3. every transition term touches at most four qubits and is supported on its declared support;
--   4. every qubit lies in at most four transition terms (interaction degree four);
--   5. the total number of transition terms is at most $204\cdot 2^n$.
--
--   These are the locality, degree and size claims of Theorem 1.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, Theorem 1 (i)-(ii) and its proof, eqs. (12), (37)-(39), pp.13-14 and 20-21

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance device_countsDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance device_countsDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- Schedule length, qubit count, locality, degree and term count (Theorem 1 (i)–(ii), (12), (37)–(39)). -/
theorem device_counts (n : ℕ) (hn : 1 ≤ n) :
    length n = 2*n^2+4*n+3 ∧
    Fintype.card (Qubit n) + 18*n + 36 = 51*2^n ∧
    (∀ j, j < length n → ∀ t ∈ transitions n j, t.support.card ≤ 4 ∧
      supportedOn n (t.support.image Sum.inr)
        (fun i j => if i.1 = j.1 then fullMatrix n t.operator i.2 j.2 else 0)) ∧
    (∀ q : Qubit n, ((List.range (length n)).map fun j =>
      ((transitions n j).filter fun t => decide (q ∈ t.support)).length).sum ≤ 4) ∧
    ((List.range (length n)).map fun j => (transitions n j).length).sum ≤ 204*2^n := by sorry

end ScalablePassiveQRAM.Device
