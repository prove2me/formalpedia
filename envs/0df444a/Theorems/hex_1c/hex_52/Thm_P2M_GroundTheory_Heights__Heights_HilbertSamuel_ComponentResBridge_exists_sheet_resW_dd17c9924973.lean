-- Prove2me | Theorems.hex_1c.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_sheet_resW_dd17c9924973
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_sheet_resW_dd17c9924973
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:35.563827+00:00
-- url     : https://prove2.me/theorems/1c52f744-6383-51b8-a3d3-58c54725c609
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists sheet res W dd17c9924973: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists sheet res W dd17
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists sheet res W dd17c9924973 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists sheet res W dd17c9924973 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L108-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSumSheet.lean#L108-L259

import Mathlib
import Definitions.hex_f2.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreSum
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_sheet_resW_dd17c9924973 {P : Ideal (MRing ι)} (L : Fin e → HermLine ι) (hP : IsArithVar P (e + 1))
    (hW : W ∈ (P.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes) (hL : ∀ j, IsSmoothHerm (L j))
    (x : R.R.M) (hx : x ∉ resBad R Ψ) :
    ∃ γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ, IsSheet P Ψ (resProj R Ψ x) (resW R Ψ x) γ ∧
      maDensity (fun j y' => pot L j (γ y')) (resProj R Ψ x) =
        pushDens R.atlas (fun j => R.pot (logH (L j))) (resProj R Ψ) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«exists_sheet_resW» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_sheet_resW_dd17c9924973
