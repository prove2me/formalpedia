-- Prove2me | solution 1 for GlobalTheory.CharFlag.lift_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:05:54.501457+00:00
-- url     : https://prove2.me/submissions/086cffbd-dbd8-449e-a57d-6cfcdd1b5f31

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_3a.hex_df.Thm_GlobalTheory_CharFlag_lift_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution (π : Representation k Γ V) (x : V) (ψ₀ : Γ →* kˣ) (hx0 : x ≠ 0)
    (hx : ∀ g, π g x = ((ψ₀ g : kˣ) : k) • x) (hS : Stab π (Submodule.span k {x})) {t : ℕ}
    (ψ : Fin t → Γ →* kˣ) (h : HasCharFlag (quotRep π _ hS) ψ) :
    HasCharFlag π (Fin.cons ψ₀ ψ : Fin (t + 1) → Γ →* kˣ) := by
  obtain ⟨R, W, rs, h0, hS1, h1, hm, hst, hinj, hstep⟩ := lift_core π _ hS ψ h
  refine ⟨R + 1, W, Fin.cons 0 fun s => (rs s).succ, h0, h1, hm, hst, ?_, fun s => ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, (Fin.succ_injective _).comp hinj⟩
    rintro ⟨s, hs⟩
    exact Fin.succ_ne_zero _ hs
  · induction s using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_zero, Fin.castSucc_zero, h0, hS1]
      exact ⟨x, Submodule.mem_span_singleton_self x, hx0, (bot_sup_eq _).symm,
        fun g => by rw [hx, sub_self]; exact Submodule.zero_mem _⟩
    | succ s => exact hstep s
end GlobalTheory.CharFlag
