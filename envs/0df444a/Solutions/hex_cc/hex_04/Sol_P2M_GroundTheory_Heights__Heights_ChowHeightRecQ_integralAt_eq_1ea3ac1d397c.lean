-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:00.253001+00:00
-- url     : https://prove2.me/submissions/3632e71b-f7c8-4acb-903f-9ae2371e115d

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_34.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_map_specFirst_60810c1809b7
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirst_eq_27ac14c10d3e
import Theorems.hex_6a.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_logFormNorm_eq_bab2e108a793
import Theorems.hex_03.hex_40.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_map_genericIdeal_90ec9b2dcad1
import Theorems.hex_79.hex_67.Thm_P2M_GroundTheory_Heights__Heights_map_specFirst_7e0c3fb03085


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
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (hC : ComplexFibreCycle.Statement) (hI : ConeIntegralPts.Statement)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    {e δ : ℕ} {P : Ideal (MRing (PBlk n))} {f : MvPolynomial (Fin (e + 1) × Fin n) ℚ} {u : Fin n → ℤ}
    (hP : IsArithVar P (e + 1))
    (hf : ReciprocityTheory.ChartRestriction.G.Geo.IsChowForm (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal P) e δ
      (map (Rat.castHom ℂ) f))
    (hsf : specFirst f (fun j => (u j : ℚ)) ≠ 0) :
    cycleIntegral (ObjectsHeight.ofPointMatrix S hS)
        (fundCycle ((ObjectsChow.genericIdeal P).map (MvPolynomial.map (Rat.castHom ℂ)))) e
        (fsLog (ObjectsHeight.ofPointMatrix S hS) fun j => Rat.castHom ℂ (u j : ℚ)) =
      arInt P (IndefiniteRowSideFullHecke.ArithBezout.linForm u) (IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)
        (fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS) := by
  have hu : (fun j => (Rat.castHom ℂ) (u j : ℚ)) = fun j => (u j : ℂ) := funext fun j => by simp
  rw [hu, RecQOfRecursion.map_genericIdeal]
  have hW : ∀ W ∈ (fundCycle (complexFibreIdeal P)).support, linForm (fun j => (u j : ℂ)) ∉ W := by
    refine ((hC n e δ P _ hP hf).2.2 _).mp ?_
    have h : IndefiniteRowSideFullHecke.ArithBezout.specFirst (fun j => (u j : ℂ)) (map (Rat.castHom ℂ) f) =
        map (Rat.castHom ℂ) (specFirst f fun j => (u j : ℚ)) := by
      rw [ObjectsChow.specFirst_eq, ObjectsChow.map_specFirst, ← hu]
      rfl
    rw [h]
    exact fun h0 => hsf (map_injective _ (Rat.castHom ℂ).injective (by rw [h0, map_zero]))
  exact (hI n e S hS P _ hP hW).trans (by rw [RecQOfRecursion.logFormNorm_eq]; rfl)
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
