-- Prove2me | Theorems.hex_1c.hex_22.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_stdPol_867a4e71afdd
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_stdPol_867a4e71afdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:11.767233+00:00
-- url     : https://prove2.me/theorems/1c22c78f-3436-5111-8766-2ec883ff891d
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr std Pol 867a4e71afdd: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr std Pol 867a4e71afdd
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr std Pol 867a4e71afdd construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr std Pol 867a4e71afdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L609-L611
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L609-L611

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_stdPol_867a4e71afdd (ψ : AddChar ℝ Circle) (a b t : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    schr ψ (stdPol ℝ) ⟨(a, b), t⟩ φ x = (ψ (t + x * b + ⅟2 * (a * b)) : ℂ) * φ (x + a) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«schr_stdPol» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_stdPol_867a4e71afdd
