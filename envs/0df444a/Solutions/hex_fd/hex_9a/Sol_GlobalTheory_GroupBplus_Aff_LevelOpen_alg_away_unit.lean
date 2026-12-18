-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.LevelOpen.alg_away_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:14:38.567944+00:00
-- url     : https://prove2.me/submissions/157e082a-692c-4394-9008-a3897a5954d8

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentationStatement
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIsLocalizationAway
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEvalEq
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionMemOpenShrink
import Definitions.hex_5c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsGlueAway
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfHopfOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevelOpen
variable {R : Type} [CommRing R]
namespace GlobalTheory.GroupBplus.Aff.LevelOpen
theorem _root_.solution {A C : Type} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C] (α : A →ₐ[R] C) (e : A)
    (h : @IsLocalization.Away A _ e C _ α.toRingHom.toAlgebra) : IsUnit (α e) := by
  letI := α.toRingHom.toAlgebra
  exact IsLocalization.Away.algebraMap_isUnit (S := C) e
end GlobalTheory.GroupBplus.Aff.LevelOpen
