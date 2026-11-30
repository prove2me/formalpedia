-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.liftP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:19.102153+00:00
-- url     : https://prove2.me/submissions/1f44c527-3ffb-4ac0-a3b4-931bd36a306d

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
import Theorems.hex_eb.hex_19.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowA_add
import Theorems.hex_08.hex_3c.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowA_smul
import Theorems.hex_78.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowA_zero
import Theorems.hex_45.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_resY_zero
import Theorems.hex_37.hex_fb.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_resY_add
import Theorems.hex_d0.hex_db.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_resY_smul
import Theorems.hex_d8.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeC_add
import Theorems.hex_ac.hex_7c.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_lift_bidet
import Theorems.hex_2a.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_pad
import Theorems.hex_6f.hex_29.Thm_Formalism_GradedWeylDivisibility_dualWeyl_mul
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ec.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_dualWeyl_mul
import Theorems.hex_3c.hex_2d.Thm_Formalism_MainNotions_flipOneThree_Pf_resY_mul
import Theorems.hex_8e.hex_ec.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_mul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : LiftP := by
  intro A _ _ r c β hβ hc u hu
  rw [standardMonomialSpanDomain A r r β] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, sz, hsz, I, hsh, rfl⟩ := hx
    obtain ⟨d, s, hd, hd0, hs, h0, hl, hres⟩ := qc_lift_bidet A r K sz hsz I
    have hdc : d ≤ c := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · rw [hd0 hr]
        exact Nat.zero_le c
      · rw [← hd ⟨0, hr⟩ rfl, hsh]
        exact hc ⟨0, hr⟩
    obtain ⟨z, hz, hz0, hzl, hzres⟩ := qc_pad A r (c - d)
    refine ⟨s * z, ?_, ?_, ?_, ?_⟩
    · have := Formalism.MainNotions.flipOneThree.Pf.dualWeyl_mul A _ _ _ _ hs hz
      rwa [qc_shapeC_add, add_zero, Nat.add_sub_cancel' hdc, hsh] at this
    · have := rowA_mul _ _ _ _ _ h0 hz0
      rwa [Nat.add_sub_cancel' hdc] at this
    · exact rowA_mul _ _ _ _ _ hl hzl
    · rw [resY_mul, hres, hzres, mul_one]
  | zero =>
    exact ⟨0, Submodule.zero_mem _, qc_rowA_zero _ _, qc_rowA_zero _ _, qc_resY_zero A r⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, h0, hl, hres⟩ := hx
    obtain ⟨t, ht, h0', hl', hres'⟩ := hy
    exact ⟨s + t, Submodule.add_mem _ hs ht, qc_rowA_add _ _ _ _ h0 h0', qc_rowA_add _ _ _ _ hl hl',
      by rw [qc_resY_add, hres, hres']⟩
  | smul a x _ hx =>
    obtain ⟨s, hs, h0, hl, hres⟩ := hx
    exact ⟨a • s, Submodule.smul_mem _ a hs, qc_rowA_smul _ _ _ _ h0, qc_rowA_smul _ _ _ _ hl,
      by rw [qc_resY_smul, hres]⟩
end Formalism.MainNotions.flipOneThree.Pf
