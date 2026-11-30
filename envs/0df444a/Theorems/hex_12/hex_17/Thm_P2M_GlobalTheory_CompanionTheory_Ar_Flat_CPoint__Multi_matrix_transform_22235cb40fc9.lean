-- Prove2me | Theorems.hex_12.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_CPoint__Multi_matrix_transform_22235cb40fc9
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_CPoint__Multi_matrix_transform_22235cb40fc9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:03.4023+00:00
-- url     : https://prove2.me/theorems/12170719-bb76-534d-8608-0379ae6316dd
-- title:
--   P2 M Global Theory Companion Theory Ar Flat CPoint  Multi matrix transform 22235cb40fc9: P2 M Global Theory Companion Theory Ar Flat CPoint  Multi matrix transform 22235cb40fc9
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat CPoint  Multi matrix transform 22235cb40fc9 construction uses the P2 M Global Theory Companion Theory Ar Flat CPoint  Multi matrix transform 22235cb40fc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiLinearCombinationDet.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiLinearCombinationDet.lean#L14-L34

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiLinearCombinationDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_CPoint__Multi_matrix_transform_22235cb40fc9 : ∀ (Ω Vs : Type) [Field Ω] [AddCommGroup Vs] [Module Ω Vs] (p : ℕ) (P : Matrix (Fin p) (Fin p) Ω) (v : Fin p → Vs),
    exteriorPower.ιMulti Ω p (fun i => ∑ k, P i k • v k) = P.det • exteriorPower.ιMulti Ω p v := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«CPoint».«ιMulti_matrix_transform» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_CPoint__Multi_matrix_transform_22235cb40fc9
