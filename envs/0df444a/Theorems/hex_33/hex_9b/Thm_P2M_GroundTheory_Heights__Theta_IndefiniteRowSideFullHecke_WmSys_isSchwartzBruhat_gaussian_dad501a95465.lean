-- Prove2me | Theorems.hex_33.hex_9b.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_isSchwartzBruhat_gaussian_dad501a95465
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_isSchwartzBruhat_gaussian_dad501a95465
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:42.30639+00:00
-- url     : https://prove2.me/theorems/339b6934-f0fa-512a-8c07-66f7ccb901d6
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys is Schwartz Bruhat gaussian dad501a95465: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys is Schwartz Br
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys is Schwartz Bruhat gaussian dad501a95465 construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys is Schwartz Bruhat gaussian dad501a95465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L630-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L630-L633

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

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_isSchwartzBruhat_gaussian_dad501a95465 :
    IsSchwartzBruhat (GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«isSchwartzBruhat_gaussian» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_isSchwartzBruhat_gaussian_dad501a95465
