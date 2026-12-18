-- Prove2me | Theorems.hex_14.hex_d3.Thm_GlobalTheory_GroupBplus_Aff_MemLoc_torsMap_inv
-- name    : GlobalTheory.GroupBplus.Aff.MemLoc.torsMap_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:25.968645+00:00
-- url     : https://prove2.me/theorems/14d392e2-b304-5ea4-90b8-22a13a7bb3c6
-- title:
--   Mem Loc: tors Map inv
-- statement:
--   The Mem Loc construction uses the tors Map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfResidueEqOne.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfResidueEqOne.lean#L34-L37

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfResidueEqOne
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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.MemLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}

theorem GlobalTheory.GroupBplus.Aff.MemLoc.torsMap_inv {B C : Type} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : Tors G N B) : torsMap φ x⁻¹ = (torsMap φ x)⁻¹ := by sorry
