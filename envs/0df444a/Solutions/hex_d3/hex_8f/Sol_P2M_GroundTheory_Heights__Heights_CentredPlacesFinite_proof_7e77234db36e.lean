-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CentredPlacesFinite_proof_7e77234db36e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:10:58.623936+00:00
-- url     : https://prove2.me/submissions/dd9a1453-d48d-46b2-b32e-9ecc860eecaf

import Mathlib
import Definitions.hex_bc.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightCentredPlacesFinite
import Definitions.hex_16.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartResidue
import Definitions.hex_99.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PCentredPlacesFinite
import Theorems.hex_53.hex_91.Thm_P2M_GroundTheory_Heights__Heights_natCard_eq_pow_length_of_finiteType_f3a3739dc0cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
namespace GroundTheory.Heights₂.Heights
namespace CentredPlacesFinite
theorem _root_.solution : CentredPlacesFinite.Statement := by
  intro L _ _ O hft _ m _
  have hq : Algebra.FiniteType ℤ (O ⧸ m) :=
    @Algebra.FiniteType.of_surjective ℤ O (O ⧸ m) _ _ _ _ _ hft (Ideal.Quotient.mkₐ ℤ m)
      (Ideal.Quotient.mkₐ_surjective ℤ m)
  let _ : Field (O ⧸ m) := Ideal.Quotient.field m
  obtain ⟨hp, -⟩ :=
    @natCard_eq_pow_length_of_finiteType (O ⧸ m) _
      (by convert hq <;> rfl) (ringChar (O ⧸ m))
      (ringChar.charP _)
  set p := ringChar (O ⧸ m)
  have hpm : (p : O) ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (O ⧸ m) p
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine (FinitePlace.hasFiniteMulSupport hp0).subset fun w hw ↦ ?_
  have hlt := (hw.2 (p : O)).mpr hpm
  have hcoe : ((p : O) : L) = (p : L) := by simp
  rw [hcoe] at hlt
  exact hlt.ne
end CentredPlacesFinite
end GroundTheory.Heights₂.Heights
