-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_DiagonalLocalDVR_proof_31bbba9067fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:15.700772+00:00
-- url     : https://prove2.me/submissions/b3900f00-e0ff-4608-bf26-15b77469d93f

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_a8.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalLocalDVR
import Theorems.hex_00.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial IsLocalRing
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace DiagonalLocalDVR
theorem _root_.solution (h0 : DiagonalQuotient.Statement) : DiagonalLocalDVR.Statement := by
  intro R _ _ _
  have hd : (diagonalIdeal R).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact (h0 R).2.2.1 inferInstance
  have hm : (mixedDiagonalIdeal R).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact (h0 R).2.2.2.2.2 inferInstance
  have h1 : (X 0 - X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![(1 : R), 0]) h
    simp at this
  have h2 : (1 - X 0 * X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![(0 : R), 0]) h
    simp at this
  exact ⟨⟨hd, @localization_span_singleton_dvr _ _ _ _ _ h1 hd⟩,
    ⟨hm, @localization_span_singleton_dvr _ _ _ _ _ h2 hm⟩⟩
end DiagonalLocalDVR
end GroundTheory.Heights₂.Heights.FlagBundles
