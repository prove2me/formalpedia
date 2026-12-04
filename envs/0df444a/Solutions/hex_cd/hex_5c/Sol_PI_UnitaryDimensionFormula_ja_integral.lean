-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.ja_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:52:36.902135+00:00
-- url     : https://prove2.me/submissions/1a34b974-3920-41ff-86ab-f90e081a5651

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
import Theorems.hex_b3.hex_af.Thm_PI_UnitaryDimensionFormula_ja_genR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.MainNotions.S Polynomial
open PI PI.UnitaryDimensionFormula
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (m : IntAf F E) : IsIntegral (jaT F E) m := by

  let S : Subring (E ⊗[F] Af F) :=
    (integralClosure (jaT F E) (IntAf F E)).toSubring.map (IntAf F E).subtype
  have hle : IntAf F E ≤ S := by
    apply Subring.closure_le.2
    rintro x (⟨⟨y, hy⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
    · obtain ⟨o, rfl⟩ := RingHom.mem_range.1 hy
      refine Subring.mem_map.2 ⟨jaL F E o, ?_, rfl⟩
      have h0 : IsIntegral ℤ o := by
        first
          | exact Algebra.IsIntegral.isIntegral o
          | exact NumberField.RingOfIntegers.isIntegral o
      have h1 : IsIntegral ℤ (jaL F E o) := h0.map (jaL F E).toIntAlgHom
      show jaL F E o ∈ integralClosure (jaT F E) (IntAf F E)
      exact h1.tower_top
    · have hw : (⟨(1 : E) ⊗ₜ[F] y, ja_genR F E y hy⟩ : IntAf F E) ∈ jaT F E :=
        Subring.mem_comap.2 (Subring.mem_map.2 ⟨y, hy, rfl⟩)
      refine Subring.mem_map.2 ⟨⟨(1 : E) ⊗ₜ[F] y, ja_genR F E y hy⟩, ?_, rfl⟩
      show _ ∈ integralClosure (jaT F E) (IntAf F E)
      exact isIntegral_algebraMap (x := (⟨_, hw⟩ : jaT F E))
  obtain ⟨x, hx, hxm⟩ := Subring.mem_map.1 (hle m.2)
  have hxm' : x = m := Subtype.ext hxm
  subst hxm'
  exact hx
end PI.UnitaryDimensionFormula
