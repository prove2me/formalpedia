-- Prove2me | Theorems.hex_2a.hex_5b.Thm_PvsNP_SuccinctCheckpointLimits_guarded_prefix_tags_eq_iff
-- name    : PvsNP.SuccinctCheckpointLimits.guarded_prefix_tags_eq_iff
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T07:42:23.189736+00:00
-- url     : https://prove2.me/theorems/2a5bcf51-3036-4a6c-a30b-76a33c1e7cea
-- title:
--   Exact MCSP prefix tags distinguish a satisfiable guard
-- statement:
--   Fix a native Boolean gate bound m. The first address bit selects a lower prefix or an upper suffix, and m distinct payload wires avoid this selector and a spare guard bit. Suppose the guarded old table and the zero old table each have m-gate descriptions. A sufficient checkpoint tag agrees whenever two descriptions write equal lower halves, and tag equality guarantees identical bounded-gate verdicts for every common upper half. Then the tags of those two legal prefixes agree exactly when the guarded old prefix has no true entry.
-- source:
--   Native bounded-fan-in circuit complexity and exact MCSP prefix checkpoints.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.SuccinctCheckpointLimits.guarded_prefix_tags_eq_iff {n m : ℕ} {Tag : Type}
    (positive : 0 < n) (u : Fin n) (payload : Fin m ↪ Fin n) (psi : Table n)
    (different : (⟨0,positive⟩ : Fin n) ≠ u)
    (selectorFree : ∀ j, payload j ≠ ⟨0,positive⟩) (guardFree : ∀ j, payload j ≠ u)
    (oldFits : gateBound (fun a => a u && psi a) m) (zeroFits : gateBound (fun _ : Fin n → Bool => false) m)
    (tag : {table : Table n // gateBound table m} → Tag)
    (canonical : ∀ p q, (∀ a : Fin n → Bool, a ⟨0,positive⟩ = false → p.val a = q.val a) → tag p = tag q)
    (sound : ∀ p q, tag p = tag q → ∀ suffix : Table n,
      gateBound (fun a => if a ⟨0,positive⟩ then suffix a else p.val a) m ↔
        gateBound (fun a => if a ⟨0,positive⟩ then suffix a else q.val a) m) :
    tag ⟨(fun a => a u && psi a), oldFits⟩ = tag ⟨(fun _ => false), zeroFits⟩ ↔
      ¬ ∃ a : Fin n → Bool, a ⟨0,positive⟩ = false ∧ a u = true ∧ psi a = true := by sorry
