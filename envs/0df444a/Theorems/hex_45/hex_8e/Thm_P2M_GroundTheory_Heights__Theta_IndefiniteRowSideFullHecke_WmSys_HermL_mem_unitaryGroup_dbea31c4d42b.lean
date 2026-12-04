-- Prove2me | Theorems.hex_45.hex_8e.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_HermL_mem_unitaryGroup_dbea31c4d42b
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_HermL_mem_unitaryGroup_dbea31c4d42b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:43.270632+00:00
-- url     : https://prove2.me/theorems/458e3c70-7d0f-5935-a7a0-efc6459a183f
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys Herm L mem unitary Group dbea31c4d42b: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys Herm L mem unitar
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys Herm L mem unitary Group dbea31c4d42b construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys Herm L mem unitary Group dbea31c4d42b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L42-L43

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Theorems.hex_40.hex_1d.Thm_GroundTheory_Automorphic_HermitianForm_mem_unitaryGroup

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
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable (A : Type*) [AddCommGroup A] [Module E A]
variable {F E A}
open GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys.HermL

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_HermL_mem_unitaryGroup_dbea31c4d42b {h : HermL F E A} {g : A ≃ₗ[E] A} :
    g ∈ h.unitaryGroup ↔ ∀ x y, h.form (g x) (g y) = h.form x y := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«HermL».«mem_unitaryGroup» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_HermL_mem_unitaryGroup_dbea31c4d42b
