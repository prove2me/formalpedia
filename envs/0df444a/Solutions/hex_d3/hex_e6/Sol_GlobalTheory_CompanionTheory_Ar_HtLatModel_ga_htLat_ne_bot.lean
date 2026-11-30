-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_htLat_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:37.756138+00:00
-- url     : https://prove2.me/submissions/ecaea3d9-1747-4acd-bc18-3f4397350efb

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Theorems.hex_77.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_id_mem_htLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution [IsIntegral X] (p : Cpt ξ) (N : ℕ) (hN : IsUnit (N : X.presheaf.stalk p.1)) :
    (LieInh.gaLie ξ).htLat N p ≠ ⊥ := fun h => by
  have := ga_id_mem_htLat p N hN
  rw [h, Submodule.mem_bot] at this
  exact one_ne_zero (LinearMap.congr_fun this (1 : Ω))
end GlobalTheory.CompanionTheory.Ar.HtLatModel
