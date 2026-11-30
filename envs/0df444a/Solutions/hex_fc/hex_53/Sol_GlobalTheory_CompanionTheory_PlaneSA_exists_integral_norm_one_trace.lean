-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.exists_integral_norm_one_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:34.176235+00:00
-- url     : https://prove2.me/submissions/b0dcbd8b-2ae2-4fc9-96d2-ef4c3bae5754

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
import Theorems.hex_64.hex_f5.Thm_GlobalTheory_CompanionTheory_PlaneSA_eventually_valued_eq_one
import Theorems.hex_1f.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_exists_integral_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution :
    ∀ {F : Type} [Field F] [NumberField F] (d β : F), d ≠ 0 → β ≠ 0 →
      ∀ᶠ v in Filter.cofinite (α := HeightOneSpectrum (𝓞 F)), ∀ t ∈ Ov v,
        ∃ b : Q d β (Kp (Sum.inr v : Pl F)), qn b = 1 ∧ 2 * b.re = t ∧ IntQ v b := by
  intro F _ _ d β hd hβ
  filter_upwards [eventually_valued_eq_one hd, eventually_valued_eq_one hβ,
    eventually_valued_eq_one (two_ne_zero : (2 : F) ≠ 0)] with v hdv hβv h2v t ht
  rw [map_ofNat] at h2v
  obtain ⟨a₀, h₀, a₁, h₁, a₂, h₂, a₃, h₃, htr, hn⟩ := exists_integral_coords v h2v hdv hβv ht
  exact ⟨⟨a₀, a₁, a₂, a₃⟩, hn, htr, h₀, h₁, h₂, h₃⟩
end GlobalTheory.CompanionTheory.PlaneSA
