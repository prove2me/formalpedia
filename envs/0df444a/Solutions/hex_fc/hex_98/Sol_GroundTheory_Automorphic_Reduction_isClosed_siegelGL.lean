-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isClosed_siegelGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:23.525788+00:00
-- url     : https://prove2.me/submissions/b5a1aca3-5d16-4060-80b2-c5dac1913996

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_8c.hex_c2.Thm_GroundTheory_Automorphic_Reduction_isClosed_chamberGL
import Theorems.hex_e5.hex_36.Thm_GroundTheory_Automorphic_continuous_unitary_toUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
open scoped Pointwise
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {ω : Set (GL (Fin (m + 1)) 𝕜)} (hω : IsCompact ω) (t c₁ c₂ : ℝ) :
    IsClosed (siegelGL ω t c₁ c₂) := by
  have hdet : Continuous fun g : GL (Fin (m + 1)) 𝕜 => ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det‖ :=
    (Continuous.matrix_det (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜))).norm
  set Kset : Set (GL (Fin (m + 1)) 𝕜) := Set.range fun k : unitaryGroup (Fin (m + 1)) 𝕜 => Unitary.toUnits k
  have hK : IsCompact Kset := isCompact_range continuous_unitary_toUnits
  have h1 : IsClosed (ω * chamberGL (𝕜 := 𝕜) (m := m) t) :=
    (isClosed_chamberGL t).smul_left_of_isCompact hω
  have h2 : IsClosed ((ω * chamberGL (𝕜 := 𝕜) (m := m) t) * Kset) := by
    have : (ω * chamberGL (𝕜 := 𝕜) (m := m) t) * Kset =
        (Kset⁻¹ * (ω * chamberGL (𝕜 := 𝕜) (m := m) t)⁻¹)⁻¹ := by
      rw [_root_.mul_inv_rev, inv_inv, inv_inv]
    rw [this]
    exact (h1.inv.smul_left_of_isCompact hK.inv).inv
  have : siegelGL ω t c₁ c₂ =
      {g : GL (Fin (m + 1)) 𝕜 | c₁ ≤ ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det‖} ∩
      {g : GL (Fin (m + 1)) 𝕜 | ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det‖ ≤ c₂} ∩
      ((ω * chamberGL (𝕜 := 𝕜) (m := m) t) * Kset) := by
    ext g
    constructor
    · rintro ⟨ha, hb, b, hbω, r, hr, k, rfl⟩
      exact ⟨⟨ha, hb⟩, _, ⟨b, hbω, _, ⟨r, hr, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨⟨ha, hb⟩, _, ⟨b, hbω, _, ⟨r, hr, rfl⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨ha, hb, b, hbω, r, hr, k, rfl⟩
  rw [this]
  exact ((isClosed_le continuous_const hdet).inter (isClosed_le hdet continuous_const)).inter h2
end GroundTheory.Automorphic.Reduction
