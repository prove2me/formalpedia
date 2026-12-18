-- Prove2me | Theorems.hex_2f.hex_25.Thm_GlobalTheory_GroupBplus_Aff_LevSurj_torsMap_inj
-- name    : GlobalTheory.GroupBplus.Aff.LevSurj.torsMap_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:02.764494+00:00
-- url     : https://prove2.me/theorems/2f25cbc3-d63b-5196-8558-39e516dc049a
-- title:
--   Lev Surj: tors Map inj
-- statement:
--   The Lev Surj construction uses the tors Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureDivisibilityCompat.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureDivisibilityCompat.lean#L83-L91

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityCompat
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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevSurj
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ} {A : Type} [CommRing A] [HopfAlgebra R A]

theorem GlobalTheory.GroupBplus.Aff.LevSurj.torsMap_inj {K : Type} [Field K] [Algebra R K] {θ : TorsPt G N A} (hθ : IsLevel K θ) {B C : Type} [CommRing B]
    [Algebra R B] [CommRing C] [Algebra R C] (jj : B →ₐ[R] C) (hjj : Function.Injective jj) :
    Function.Injective (torsMap (G := G) (N := N) jj) := by sorry
