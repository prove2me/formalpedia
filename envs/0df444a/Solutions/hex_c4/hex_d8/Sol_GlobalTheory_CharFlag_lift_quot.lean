-- Prove2me | solution 1 for GlobalTheory.CharFlag.lift_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:05:56.307296+00:00
-- url     : https://prove2.me/submissions/2ac4511c-91ed-4dc8-979f-b4e5eb2cdb7f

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
theorem _root_.solution (π : Representation k Γ V) (S : Submodule k V) (hS : Stab π S) {t : ℕ} (ψ : Fin t → Γ →* kˣ)
    (h : HasCharFlag (quotRep π S hS) ψ) : HasCharFlag π ψ := by
  obtain ⟨R, W, rs, h0, -, h1, hm, hst, hinj, hstep⟩ := lift_core π S hS ψ h
  exact ⟨R + 1, W, fun s => (rs s).succ, h0, h1, hm, hst, (Fin.succ_injective _).comp hinj, hstep⟩
end GlobalTheory.CharFlag
