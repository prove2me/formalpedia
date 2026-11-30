-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.RN.lenBaseChangeDVR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:36.551564+00:00
-- url     : https://prove2.me/submissions/40c6e421-6597-46ee-8a27-aac68c0ff607

import Definitions.hex_60.hex_8e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
import Definitions.hex_67.hex_71.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullLen
import Theorems.hex_66.hex_4d.Thm_Formalism_MainNotions_Gaps_RN_length_quot_span_singleton_dvr
import Theorems.hex_32.hex_10.Thm_Formalism_MainNotions_Gaps_RN_length_pi_span_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.RN
open TensorProduct IsLocalRing IsDiscreteValuationRing
namespace Formalism.MainNotions.Gaps.RN
theorem _root_.solution : LenBaseChangeDVR := by
  intro A O _ _ _ _ _ _ f hloc hinj ϖ hϖ ι _ N
  letI : Algebra A O := f.toAlgebra
  haveI : IsLocalHom (algebraMap A O) := hloc
  haveI : Module.IsTorsionFree A O := Module.IsTorsionFree.of_smul_eq_zero (fun a c h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left (fun h0 => hinj (h0.trans (map_zero f).symm)))
  haveI : Module.Flat A O := inferInstance
  have h0 : f ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (h.trans (map_zero f).symm))
  have h1 := length_pi_span_quot A O ι N
  have h2 : (IsLocalRing.maximalIdeal A).map (algebraMap A O) = Ideal.span {f ϖ} := by
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  have h3 : ((addVal O (f ϖ)).toNat : ℕ∞) = addVal O (f ϖ) :=
    ENat.coe_toNat (fun h => h0 (addVal_eq_top_iff.1 h))
  rw [IsLocalRing.length_baseChange, h2, length_quot_span_singleton_dvr _ h0] at h1
  rw [h3, mul_comm]
  exact h1
end Formalism.MainNotions.Gaps.RN
