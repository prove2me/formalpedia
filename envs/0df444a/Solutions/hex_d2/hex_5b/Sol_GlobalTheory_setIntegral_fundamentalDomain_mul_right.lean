-- Prove2me | solution 1 for GlobalTheory.setIntegral_fundamentalDomain_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:37:58.688839+00:00
-- url     : https://prove2.me/submissions/7c1ce1a1-e66e-4ab6-b83e-2296c84cf0e8

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] {μ : Measure H} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup H} [Countable Γ] {𝓕 : Set H}
theorem solution (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (y : H)
    (u : H → ℂ) (hu : ∀ γ ∈ Γ, ∀ h, u (γ * h) = u h) :
    ∫ h in 𝓕, u (h * y) ∂μ = ∫ h in 𝓕, u h ∂μ := by
  open scoped Pointwise in
  have hmp : MeasurePreserving (fun h : H => h * y) μ μ := measurePreserving_mul_right μ y
  rw [← hmp.setIntegral_image_emb (measurableEmbedding_mulRight y) u 𝓕]
  have himg : (fun h : H => h * y) '' 𝓕 = MulOpposite.op y • 𝓕 := by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [himg]
  exact (h𝓕.smul_of_comm (MulOpposite.op y)).setIntegral_eq h𝓕 (fun γ x => hu γ γ.2 x)
