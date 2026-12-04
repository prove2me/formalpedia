-- Prove2me | solution 1 for Formalism.L2.Col.ocbPhi_unitV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:27.294481+00:00
-- url     : https://prove2.me/submissions/f7c5bc26-b70b-47b4-a03f-28dbe86b9952

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (σ : K →+* ℂ) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : E) :
    σ (LocE.unitV χ a) = @ocbChiV (𝓞 E ⧸ P.asIdeal) (resField P) ((Units.map (σ : K →* ℂ)).comp χ) (redP P a) := by
  letI := resField P
  unfold LocE.unitV ocbChiV
  by_cases hx : redP P a = 0
  · have hnu : ¬ IsUnit (redP P a) := by
      rw [hx]
      exact not_isUnit_zero
    rw [dif_neg hnu, dif_pos hx, map_zero]
  · have hu : IsUnit (redP P a) := isUnit_iff_ne_zero.mpr hx
    rw [dif_pos hu, dif_neg hx]
    rw [show hu.unit = Units.mk0 _ hx from Units.ext rfl]
    rfl
end Formalism.L2.Col
