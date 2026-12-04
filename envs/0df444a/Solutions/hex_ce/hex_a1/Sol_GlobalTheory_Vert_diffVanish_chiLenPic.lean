-- Prove2me | solution 1 for GlobalTheory.Vert.diffVanish_chiLenPic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:49:45.561168+00:00
-- url     : https://prove2.me/submissions/9f40784a-53fa-444c-be97-0a0cd1b40eff

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_29.hex_17.Thm_GlobalTheory_Vert_chiLenPic_eq_zero_of_isZero
import Theorems.hex_84.hex_eb.Thm_GlobalTheory_Vert_bwdDiff_chiLenPic
import Theorems.hex_37.hex_ef.Thm_GlobalTheory_IsAmpleLB_exists_sub_of_mono_cutHom
import Theorems.hex_d7.hex_32.Thm_GlobalTheory_QCoh_suppDim_lt_zero_iff
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_diffVanish_of_generators
import Theorems.hex_d5.hex_22.Thm_GlobalTheory_diffVanish_zero_iff
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_suppDim_cut_add_one_le
import Theorems.hex_3a.hex_50.Thm_P2M_GlobalTheory_multiDiff_cons__e9b475c9a4ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}
namespace GlobalTheory.Vert
theorem _root_.solution [IsLocallyNoetherian X] {A : LB X} (hA : IsAmpleLB A)
    [IsFiniteQC F] (h : FiniteLenTwists R F) {n : ℕ} (hn : suppDim F < n) :
    DiffVanish n (chiLenPic R F) := by
  induction n generalizing F with
  | zero => exact diffVanish_zero_iff.2 (chiLenPic_eq_zero_of_isZero R (suppDim_lt_zero_iff.1 hn))
  | succ n ih =>
    refine diffVanish_of_generators
      (S := {c | ∃ (L : LB X) (hL : L.IsLB) (s : L.Sec), Mono (cutHom F hL s) ∧ c = cls L hL})
      (eq_top_iff.2 fun c _ => ?_) fun g hg => ?_
    · obtain ⟨P, Q, hP, hQ, s, t, hs, ht, rfl⟩ := hA.exists_sub_of_mono_cutHom F c
      exact sub_mem (AddSubgroup.subset_closure ⟨P, hP, s, hs, rfl⟩)
        (AddSubgroup.subset_closure ⟨Q, hQ, t, ht, rfl⟩)
    · obtain ⟨L, hL, s, hs, e⟩ := hg 0
      rw [← Fin.cons_self_tail g, multiDiff_cons', e, (bwdDiff_chiLenPic hL s h).2]
      refine ih (bwdDiff_chiLenPic hL s h).1 ?_ _
      have := (suppDim_cut_add_one_le F hL s).trans_lt hn
      by_contra hc
      rw [not_lt] at hc
      refine this.not_ge ?_
      push_cast
      exact add_le_add_left hc 1
end GlobalTheory.Vert
