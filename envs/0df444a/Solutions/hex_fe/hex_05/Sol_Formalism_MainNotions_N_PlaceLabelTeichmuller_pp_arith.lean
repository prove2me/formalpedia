-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.pp_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:35:17.848197+00:00
-- url     : https://prove2.me/submissions/4bc1497d-fa5f-436d-b1bd-ec1b8868ccbe

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (l n : ℕ) (hl : l.Prime) (hn : 0 < n) :
    l ^ n.factorization l * (((l ^ n.factorization l : ℕ) : ZMod (n / l ^ n.factorization l))⁻¹).val ≡
      (ordProj[l] n) ^ Nat.totient (ordCompl[l] n) [MOD n] := by
  set P := l ^ n.factorization l with hP
  set Q := n / P with hQdef
  have hPQ : P * Q = n := Nat.ordProj_mul_ordCompl_eq_self n l
  have hQpos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h, mul_zero] at hPQ
      omega
    · exact h
  have hcop : Nat.Coprime P Q := (Nat.coprime_ordCompl hl hn.ne').pow_left _
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have htot : 0 < Nat.totient Q := by
    first
    | exact Nat.totient_pos.mpr hQpos
    | exact Nat.totient_pos hQpos
  rw [← hPQ]
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
  · have h1 : P ∣ P * ((P : ZMod Q)⁻¹).val := dvd_mul_right _ _
    have h2 : P ∣ P ^ Nat.totient Q := dvd_pow_self P htot.ne'
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  · have h1 : P * ((P : ZMod Q)⁻¹).val ≡ 1 [MOD Q] := by
      first
      | rw [← ZMod.natCast_eq_natCast_iff]
      | rw [← ZMod.eq_iff_modEq_nat]
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.coe_mul_inv_eq_one P hcop
    exact h1.trans (Nat.ModEq.pow_totient hcop).symm
end Formalism.MainNotions.N.PlaceLabelTeichmuller
