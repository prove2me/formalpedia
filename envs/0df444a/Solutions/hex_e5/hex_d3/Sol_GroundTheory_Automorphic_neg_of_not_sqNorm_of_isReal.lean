-- Prove2me | solution 1 for GroundTheory.Automorphic.neg_of_not_sqNorm_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:58:26.77673+00:00
-- url     : https://prove2.me/submissions/a049b09d-7319-45aa-a0f5-51d29220e927

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Theorems.hex_32.hex_c2.Thm_GroundTheory_Automorphic_exists_sq_iff_of_isReal
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_77.hex_c3.Thm_GroundTheory_Automorphic_sqNorm_of_eq_sq
import Theorems.hex_de.hex_f3.Thm_GroundTheory_Automorphic_sqNorm_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
variable {K : Type*} [Field K] {v : InfinitePlace K}
namespace GroundTheory.Automorphic
theorem _root_.solution (hv : v.IsReal) {d β : v.Completion} (hd : d ≠ 0)
    (h : ¬ SqNorm d β) :
    ringEquivRealOfIsReal hv d < 0 ∧ ringEquivRealOfIsReal hv β < 0 := by
  have h2 : (2 : v.Completion) ≠ 0 := by
    intro h0
    have := congrArg (ringEquivRealOfIsReal hv) h0
    rw [map_ofNat, map_zero] at this
    norm_num at this
  constructor
  · by_contra H
    push Not at H
    obtain ⟨r, hr⟩ := (exists_sq_iff_of_isReal hv d).2 H
    have hr0 : r ≠ 0 := by rintro rfl; exact hd (by rw [← hr]; ring)
    exact h (sqNorm_of_eq_sq h2 hr.symm hr0 β)
  · by_contra H
    push Not at H
    obtain ⟨r, hr⟩ := (exists_sq_iff_of_isReal hv β).2 H
    exact h (hr ▸ sqNorm_sq d r)
end GroundTheory.Automorphic
