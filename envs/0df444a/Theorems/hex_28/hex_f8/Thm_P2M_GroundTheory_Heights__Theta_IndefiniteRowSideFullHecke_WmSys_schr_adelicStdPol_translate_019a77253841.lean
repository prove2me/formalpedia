-- Prove2me | Theorems.hex_28.hex_f8.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_adelicStdPol_translate_019a77253841
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_adelicStdPol_translate_019a77253841
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:55.788751+00:00
-- url     : https://prove2.me/theorems/28f8f5d0-0f93-5be3-b66a-472b5e380bf9
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr adelic Std Pol translate 019a77253841: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr adelic
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr adelic Std Pol translate 019a77253841 construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys schr adelic Std Pol translate 019a77253841 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L644-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L644-L654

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

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_adelicStdPol_translate_019a77253841 (ψ : AddChar 𝔸[ℚ] Circle) (q : ℚ)
    (φ : AdelicPoints ℚ ℚ → ℂ) (x : AdelicPoints ℚ ℚ) :
    letI := invertibleTwoAdele ℚ
    schr ψ adelicStdPol ⟨(1 : 𝔸[ℚ]) ⊗ₜ ((q, 0) : ℚ × ℚ), 0⟩ φ x = φ (x + (1 : 𝔸[ℚ]) ⊗ₜ q) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«schr_adelicStdPol_translate» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_schr_adelicStdPol_translate_019a77253841
