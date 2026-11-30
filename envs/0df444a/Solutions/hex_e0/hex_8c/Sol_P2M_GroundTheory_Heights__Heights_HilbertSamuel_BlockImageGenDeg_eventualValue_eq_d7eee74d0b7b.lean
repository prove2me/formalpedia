-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eventualValue_eq_d7eee74d0b7b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:08:40.930156+00:00
-- url     : https://prove2.me/submissions/2d453803-ee86-4b3e-bab1-4c55cc1afa52

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff diffStep eventualValue intNum)
open fwdDiff
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
theorem _root_.solution {K : Type*} (f : (K → ℤ) → ℤ) (e : ℚ) (h : ∀ᶠ m in Filter.atTop, (f m : ℚ) = e) :
    (eventualValue f : ℚ) = e := by
  have hex : ∃ c, ∀ᶠ m in Filter.atTop, f m = c := by
    obtain ⟨m, hm⟩ := h.exists
    exact ⟨f m, h.mono fun m' hm' => by exact_mod_cast hm'.trans hm.symm⟩
  unfold eventualValue
  rw [dif_pos hex]
  obtain ⟨m, hm1, hm2⟩ := (hex.choose_spec.and h).exists
  rw [← hm1]
  exact hm2
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
