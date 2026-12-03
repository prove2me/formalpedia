-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_proof_e217812acbaa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T00:13:09.471282+00:00
-- url     : https://prove2.me/submissions/f70cc8f6-69f2-49d0-bee7-5dc02fdd06b8

import Mathlib
import Definitions.hex_4f.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutProjection
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_22.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutContraction
import Theorems.hex_81.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_ratDiv_support_e4e2e70cb7d3
import Theorems.hex_73.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_vNumL_eq_zero_of_contract_fac902958b66
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open SegreFlagCutContraction
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreFlagCutContraction
theorem _root_.solution (hModel : SegreFlagClosureModel.Statement)
    (hProj : SegreFlagCutProjection.Statement) : SegreFlagCutContraction.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N E _ _ B B' hsame w w' x x' f g hflag M M' a₀ a₀' φ φ' hφ hφ'
    Φ _ _ _ _ e t ht k hk
  have hH : IsModelOver (pointIdeal O (flagClosurePt y w e φ φ' t (k + 1))) (d + k) := by
    have h := (hModel O ϖ hϖ Ω K ι y d hV N E B B' hsame w w' x x' f g hflag M M' a₀ a₀' φ φ' hφ hφ'
      Φ e t ht (k + 1) (by omega) (by omega)).1
    simpa using h
  obtain ⟨hp1, hp2⟩ := hProj O ϖ hϖ Ω K ι y d hV N E B B' hsame w w' x x' f g hflag M M' a₀ a₀' φ φ' hφ hφ'
    Φ e t ht k hk
  refine ⟨fun cs ch s h hs hh hdeg hsP hhP hval W hϖW hW l hl hl0 => ?_,
    fun cs ch s h hs hh hdeg hsP hhP hval W hϖW hW l hl hl0 => ?_⟩
  · obtain ⟨hWp, hPW, hWm⟩ := ratDiv_support hH.multiProj.multiHomog hs hh hW
    refine vNumL_eq_zero_of_contract hϖ hH hPW hWm hϖW Function.Embedding.some
      (hp1 cs ch s h hs hh hdeg hsP hhP hval W hϖW hW) l hl fun b hb o ho => ?_
    cases o with
    | none => exact hl0 b hb
    | some o => exact absurd ⟨o, rfl⟩ ho
  · obtain ⟨hWp, hPW, hWm⟩ := ratDiv_support hH.multiProj.multiHomog hs hh hW
    refine vNumL_eq_zero_of_contract hϖ hH hPW hWm hϖW secondFactorBlocks
      (hp2 cs ch s h hs hh hdeg hsP hhP hval W hϖW hW) l hl fun b hb o ho => ?_
    rcases o with _ | _ | o
    · exact absurd ⟨none, rfl⟩ ho
    · exact hl0 b hb
    · exact absurd ⟨some o, rfl⟩ ho
end SegreFlagCutContraction
end GroundTheory.Heights₂.Heights.NumbersDVR
