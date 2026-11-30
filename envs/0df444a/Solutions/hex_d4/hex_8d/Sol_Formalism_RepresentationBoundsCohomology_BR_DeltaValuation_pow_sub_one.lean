-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.DeltaValuation.pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:39:03.660886+00:00
-- url     : https://prove2.me/submissions/601c90cd-2c4f-4438-a760-7754d5cfa697

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Theorems.hex_1d.hex_38.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_nonunit_mul
import Theorems.hex_40.hex_68.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_geom_unit
import Theorems.hex_7e.hex_60.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
open Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
theorem _root_.solution {l : ℕ} (hp : l.Prime) (hl : ¬ IsUnit (l : O)) (x : O) (s : ℕ) (hs : 1 ≤ s)
    (hs2 : l = 2 → 2 ≤ s) (h : ∃ y : Oˣ, x - 1 = (l : O) ^ s * y) (n : ℕ) (hn : n ≠ 0) :
    ∃ y : Oˣ, x ^ n - 1 = (l : O) ^ (s + padicValNat l n) * y := by
  have : Fact l.Prime := ⟨hp⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hp.ne_one
  have hm0 : m ≠ 0 := fun h0 => hm (by rw [h0]; exact dvd_zero _)
  have hv : padicValNat l (l ^ k * m) = k := by
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  obtain ⟨y, hy⟩ := iter hp hl x s hs hs2 h k
  have hnu : ¬ IsUnit (x ^ (l ^ k) - 1) := by
    rw [hy, show s + k = (s + k - 1) + 1 by omega, pow_succ', mul_assoc]
    exact nonunit_mul hl _
  have hg := geom_unit hl ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm hnu
  refine ⟨y * hg.unit, ?_⟩
  rw [hv, pow_mul, ← mul_geom_sum, hy]
  push_cast
  rw [IsUnit.unit_spec]
  ring
end Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
