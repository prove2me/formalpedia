-- Prove2me | Theorems.hex_15.hex_27.Thm_GlobalTheory_GroupBplus_Aff_TorsLift_extendAway_apply
-- name    : GlobalTheory.GroupBplus.Aff.TorsLift.extendAway_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:04:29.106968+00:00
-- url     : https://prove2.me/theorems/15270d3c-0aec-5f0d-beb9-681efe1b69df
-- title:
--   Tors Lift: extend Away apply
-- statement:
--   The Tors Lift construction uses the extend Away apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOut.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOut.lean#L39-L42

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_87.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOut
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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.TorsLift

theorem GlobalTheory.GroupBplus.Aff.TorsLift.extendAway_apply {R : Type} [CommRing R] (r : R) {A T : Type} [CommRing A] [Algebra R A]
    [Algebra (Localization.Away r) A] [IsScalarTower R (Localization.Away r) A] [CommRing T] [Algebra R T]
    [Algebra (Localization.Away r) T] [IsScalarTower R (Localization.Away r) T] (f : A →ₐ[R] T) (a : A) :
    extendAway r f a = f a := by sorry

attribute [defeq] GlobalTheory.GroupBplus.Aff.TorsLift.extendAway_apply
