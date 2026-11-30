-- Prove2me | Theorems.hex_24.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_ram_null_4a4b731c97ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_ram_null_4a4b731c97ca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:19:19.76836+00:00
-- url     : https://prove2.me/theorems/24a87989-22a0-4f97-b30d-99e466b57016
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge ram null 4a4b731c97ca: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge ram null 4a4b731c97ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge ram null 4a4b731c97ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge ram null 4a4b731c97ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L25-L31

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Theorems.hex_0c.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ram_null

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_ram_null_4a4b731c97ca (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | Ψ (segre (R.lift x x)) 0 ≠ 0 ∧
      ∃ k, x ∈ (R.A.chart k).source ∧
        LinearMap.det (fderiv ℂ (brQ R Ψ ∘ (R.A.chart k).symm) (R.A.chart k x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) = 0}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«ram_null» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_ram_null_4a4b731c97ca
