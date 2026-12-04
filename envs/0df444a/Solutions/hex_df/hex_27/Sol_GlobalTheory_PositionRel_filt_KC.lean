-- Prove2me | solution 1 for GlobalTheory.PositionRel.filt_KC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:47:01.091948+00:00
-- url     : https://prove2.me/submissions/a7df977c-f7ac-4769-8314-b09fa32cc250

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_PositionRel_isPC_eNC
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_PositionRel_isPC_comm_KC
import Theorems.hex_f4.hex_bd.Thm_GlobalTheory_PositionRel_word_zero
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_PositionRel_word_succ
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_PositionRel_filt_mono
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_PositionRel_word_mem
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_PositionRel_filt_map
import Theorems.hex_c5.hex_8b.Thm_GlobalTheory_PositionRel_filt_X
import Theorems.hex_2c.hex_4c.Thm_GlobalTheory_PositionRel_act_pc_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
namespace GlobalTheory.PositionRel
theorem _root_.solution (hlie : IsLieAct act) (hN : KStable act N) {Z : Mat R S} (hZ : IsKC Z) {m : ℕ} :
    ∀ v ∈ filt act N m, act Z v ∈ filt act N m := by
  have key : ∀ (j : ℕ) (h : Fin j → NC R S) (n : N), act Z (word act h n) ∈ filt act N j := by
    intro j
    induction j with
    | zero =>
      intro h n
      have := word_mem act N le_rfl h ⟨act Z n, hN Z hZ n n.2⟩
      rwa [word_zero, Module.End.one_apply] at this ⊢
    | succ j ih =>
      intro h n
      rw [word_succ, Module.End.mul_apply]
      have hw : word act (Fin.tail h) n ∈ filt act N j := word_mem act N le_rfl _ n
      have e : act Z (act (eNC (h 0)) (word act (Fin.tail h) n)) =
          act (eNC (h 0)) (act Z (word act (Fin.tail h) n)) +
            act (Z * eNC (h 0) - eNC (h 0) * Z) (word act (Fin.tail h) n) := by
        rw [hlie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]; abel
      rw [e]
      exact add_mem (filt_X act N _ _ (ih _ n)) (act_pc_mem act N (isPC_comm_KC hZ (isPC_eNC _)) _ hw)
  intro v hv
  exact filt_map act N (act Z) (fun j hj h n => filt_mono act N hj (key j h n)) v hv
end GlobalTheory.PositionRel
