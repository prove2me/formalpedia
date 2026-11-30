-- Prove2me | solution 1 for MassDataIdxStImB.parG_map_glRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:16:32.671305+00:00
-- url     : https://prove2.me/submissions/336162b8-a390-4198-9c51-41a77e5a5ae1

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
import Theorems.hex_16.hex_18.Thm_MassDataIdxStImB_lift_zero
import Theorems.hex_d8.hex_97.Thm_MassDataIdxStImB_lift_one
import Theorems.hex_44.hex_39.Thm_MassDataIdxStImB_map_lift
import Theorems.hex_00.hex_66.Thm_MassDataIdxStImB_par_map
import Theorems.hex_23.hex_1d.Thm_MassDataIdxRed_glRed_coe
import Theorems.hex_f2.hex_ee.Thm_MassDataIdxStIm_par_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStImB
open Matrix Formalism.FourierDecayAlt.S3 MassDataIdxStIm MassDataIdxRed
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {A B : Type} [CommRing A] [CommRing B] {r k : ℕ}
variable [Nontrivial B] (π : A →+* B) (hπ : Function.Surjective π)
namespace MassDataIdxStImB
theorem _root_.solution {P : Matrix (Fin k) (Fin k) A → Prop} {P' : Matrix (Fin k) (Fin k) B → Prop}
    (hP : GP P) (hP' : GP P') (hPP : ∀ h, P h → P' (h.map π))
    (hlift : ∀ h, P' h → P (h.map (lift π hπ))) :
    (parG (r := r) hP).map (glRed π) = parG (r := r) hP' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Par P' ((glRed π x : GL (Idx r k) B) : Matrix (Idx r k) (Idx r k) B)
    rw [glRed_coe]
    exact par_map π (map_zero π) (map_one π) hPP hx
  · intro hy
    have hy' : Par P' (y : Matrix (Idx r k) (Idx r k) B) := hy
    have hx : Par P ((y : Matrix (Idx r k) (Idx r k) B).map (lift π hπ)) :=
      par_map _ (lift_zero π hπ) (lift_one π hπ) hlift hy'
    refine ⟨Matrix.GeneralLinearGroup.mk'' _ (par_det hP hx), hx, ?_⟩
    apply Units.ext
    rw [glRed_coe]
    exact map_lift π hπ _
end MassDataIdxStImB
