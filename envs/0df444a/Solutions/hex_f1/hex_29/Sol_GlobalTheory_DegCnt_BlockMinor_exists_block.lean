-- Prove2me | solution 1 for GlobalTheory.DegCnt.BlockMinor.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:58:58.287448+00:00
-- url     : https://prove2.me/submissions/c22a479e-96a8-42dc-8267-8126cce04433

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_15.hex_2a.Thm_GlobalTheory_DegCnt_BlockMinor_minor_cons
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.BlockMinor
variable {K : Type} [Field K]
namespace GlobalTheory.DegCnt.BlockMinor
theorem _root_.solution (bs : List (Kˣ × ℕ+)) (a : ℕ) (ha : a < (bs.map fun b => (b.2 : ℕ)).sum) :
    ∃ (l s : ℕ) (t : Kˣ) (ε : ℤˣ), l ≤ a ∧ a < l + s ∧ l + s ≤ (bs.map fun b => (b.2 : ℕ)).sum ∧
      (∀ b, ptEntryL bs a b = if a + b + 1 = l + (l + s) then (t : K) else 0) ∧ minor bs l ≠ 0 ∧
      minor bs (l + s) = ((ε : ℤ) : K) * (t : K) ^ s * minor bs l := by
  induction bs generalizing a with
  | nil => simp at ha
  | cons p bs ih =>
    obtain ⟨t, s⟩ := p
    simp only [List.map_cons, List.sum_cons] at ha ⊢
    by_cases h : a < s
    · obtain ⟨ε, hε⟩ := minor_cons t s bs 0
      refine ⟨0, s, t, ε, by omega, by omega, by omega, fun b => ?_, by simp [minor], ?_⟩
      · simp only [ptEntryL]
        split_ifs <;> first | rfl | omega
      · rw [add_comm, hε]
        simp [minor]
    · obtain ⟨l, s', t', ε, h1, h2, h3, h4, h5, h6⟩ := ih (a - s) (by omega)
      obtain ⟨ε₁, h7⟩ := minor_cons t s bs l
      obtain ⟨ε₂, h8⟩ := minor_cons t s bs (l + s')
      refine ⟨s + l, s', t', ε₂ * ε * ε₁, by omega, by omega, by omega, fun b => ?_, ?_, ?_⟩
      · simp only [ptEntryL, h4]
        split_ifs <;> first | rfl | omega
      · rw [h7]
        refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ t.ne_zero)) h5
        rcases Int.units_eq_one_or ε₁ with h | h <;> simp [h]
      · rw [add_assoc, h8, h7, h6]
        have : ((ε₁ : ℤ) : K) * ((ε₁ : ℤ) : K) = 1 := by
          rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
        push_cast
        linear_combination (-(((ε₂ : ℤ) : K) * (t : K) ^ (s : ℕ) * (((ε : ℤ) : K) * (t' : K) ^ s' * minor bs l))) * this
end GlobalTheory.DegCnt.BlockMinor
