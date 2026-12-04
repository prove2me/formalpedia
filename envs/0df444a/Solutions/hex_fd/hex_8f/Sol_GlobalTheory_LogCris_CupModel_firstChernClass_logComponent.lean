-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.firstChernClass_logComponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:28.93215+00:00
-- url     : https://prove2.me/submissions/22db1918-e7b7-4260-9f52-35eb46ab711f

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
import Theorems.hex_81.hex_54.Thm_GlobalTheory_LogCris_CupModel_exists_unit_lift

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
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution (i : L.ι) : IsFirstChernClassOfLineBundle (LB.ofComp i : LB L) 0 := by
  choose w hw using fun T : Thick L => exists_unit_lift T (T.v i)
  refine ⟨fun {T T'} φ => φ.u i * Units.map φ.φ.toMonoidHom (w T) * (w T')⁻¹, 0, fun {T T'} φ => ?_,
    fun s => ?_, Submodule.Quotient.mk_zero _⟩
  · have h := φ.hv i
    have e : Units.map (Ideal.Quotient.mk T'.J).toMonoidHom (Units.map φ.φ.toMonoidHom (w T)) =
        Units.map (Ideal.quotientMap T'.J φ.φ φ.hle).toMonoidHom (T.v i) := by
      rw [← hw T]; exact Units.ext rfl
    change _ = L.g T'.α T.α i T'.y
    rw [map_mul, map_mul, map_inv, hw T', e, ← h, mul_inv_cancel_comm]
  · have e : chainUnit (fun {T T'} φ => φ.u i * Units.map φ.φ.toMonoidHom (w T) * (w T')⁻¹) s = 1 := by
      have c : s.map' 0 2 = s.map' 0 1 ≫ s.map' 1 2 := s.map'_comp 0 1 2
      have key : ∀ {T T' T'' : Thick L} (f : T ⟶ T') (g : T' ⟶ T''),
          Units.map g.φ.toMonoidHom (f.u i * Units.map f.φ.toMonoidHom (w T) * (w T')⁻¹) *
            (g.u i * Units.map g.φ.toMonoidHom (w T') * (w T'')⁻¹) *
            ((f ≫ g).u i * Units.map (f ≫ g).φ.toMonoidHom (w T) * (w T'')⁻¹)⁻¹ = 1 := by
        intro T T' T'' f g
        have e1 : (f ≫ g).u i = g.u i * Units.map g.φ.toMonoidHom (f.u i) := rfl
        have e2 : Units.map (f ≫ g).φ.toMonoidHom (w T) =
          Units.map g.φ.toMonoidHom (Units.map f.φ.toMonoidHom (w T)) := Units.ext rfl
        rw [e1, e2, map_mul, map_mul, map_inv, mul_inv_eq_one]
        generalize Units.map g.φ.toMonoidHom (w T') = A
        generalize Units.map g.φ.toMonoidHom (f.u i) = B
        generalize Units.map g.φ.toMonoidHom (Units.map f.φ.toMonoidHom (w T)) = C
        calc B * C * A⁻¹ * (g.u i * A * (w T'')⁻¹) = (A⁻¹ * A) * (g.u i * B * C * (w T'')⁻¹) := by ac_rfl
          _ = _ := by rw [inv_mul_cancel, one_mul]
      have := congrArg Units.val (key (s.map' 0 1) (s.map' 1 2))
      rw [← c] at this
      exact this
    rw [e]
    exact isDPLog_one (s.obj (Fin.last 2)).δ
end GlobalTheory.LogCris.CupModel
