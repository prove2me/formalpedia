-- Prove2me | solution 1 for GlobalTheory.SteepSpan.act_word
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:45.144005+00:00
-- url     : https://prove2.me/submissions/c25eb61d-839d-4b5e-a3be-4adebf5845ae

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Theorems.hex_d5.hex_c3.Thm_GlobalTheory_SteepSpan_act_base
import Theorems.hex_8f.hex_d5.Thm_GlobalTheory_SteepSpan_nc_mem_wordSpan
import Theorems.hex_76.hex_7c.Thm_GlobalTheory_SteepSpan_word_succ
import Theorems.hex_c9.hex_34.Thm_GlobalTheory_SteepSpan_word_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V)
    (hL : ∀ Y Z : Mat R S, act (Y * Z - Z * Y) = act Y * act Z - act Z * act Y)
    (N : Submodule ℂ V) (hN : KStable act N) {n : V} (hn : n ∈ N) (k : ℕ) :
    ∀ (g : Fin k → NC R S) (Z : Mat R S), act Z (word act g n) ∈ wordSpan act N := by
  induction k with
  | zero =>
    intro g Z
    rw [word_zero]
    exact act_base act N hN Z hn
  | succ k ih =>
    intro g Z
    rw [word_succ, Module.End.mul_apply]
    have h := ih (fun i => g i.succ) (Z * eNC (g 0) - eNC (g 0) * Z)
    rw [hL, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h
    simpa using add_mem h (nc_mem_wordSpan act N (g 0) (ih (fun i => g i.succ) Z))
