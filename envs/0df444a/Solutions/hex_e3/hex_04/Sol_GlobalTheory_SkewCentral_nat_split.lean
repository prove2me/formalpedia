-- Prove2me | solution 1 for GlobalTheory.SkewCentral.nat_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:05:19.230347+00:00
-- url     : https://prove2.me/submissions/29da6c92-02a8-4301-9831-148e161c5a4e

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.SkewCentral
namespace GlobalTheory.SkewCentral
theorem _root_.solution (m : ℕ) : ∀ N : ℕ, 0 < N → ∃ a b : ℕ, N = a * b ∧ a ∣ m ^ N ∧ Nat.Coprime b m := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hc : Nat.Coprime N m
    · exact ⟨1, N, by ring, one_dvd _, hc⟩
    · obtain ⟨p, hp, hpN, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
      obtain ⟨N1, rfl⟩ := hpN
      have hN1 : 0 < N1 := Nat.pos_of_mul_pos_left hN
      have hlt : N1 < p * N1 := by nlinarith [hp.two_le]
      obtain ⟨a, b, e, ha, hb⟩ := ih N1 hlt hN1
      refine ⟨p * a, b, by rw [e]; ring, ?_, hb⟩
      calc p * a ∣ m * m ^ N1 := Nat.mul_dvd_mul hpm ha
        _ = m ^ (N1 + 1) := by ring
        _ ∣ m ^ (p * N1) := pow_dvd_pow m (by nlinarith [hp.two_le])
end GlobalTheory.SkewCentral
