-- Prove2me | Theorems.hex_19.hex_11.Thm_GlobalTheory_LocOrdUp_exists_rightInverse
-- name    : GlobalTheory.LocOrdUp.exists_rightInverse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:29.941826+00:00
-- url     : https://prove2.me/theorems/1911ffd5-3789-562e-9557-a67ec770a746
-- title:
--   Loc Ord Up: exists right Inverse
-- statement:
--   The Loc Ord Up construction uses the exists right Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonarchimedeanNormBaseChange.lean#L16-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonarchimedeanNormBaseChange.lean#L16-L52

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_b2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIndexValuationCompatStatement
import Definitions.hex_31.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChange
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Matrix
open GlobalTheory GlobalTheory.LocOrdUp

theorem GlobalTheory.LocOrdUp.exists_rightInverse {V K : Type} [CommRing V] [IsDomain V] [IsPrincipalIdealRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] {m n : ℕ} (U : Matrix (Fin m) (Fin n) V)
    (h : ∀ (a : Fin n → V) (c : Fin m → K), c ᵥ* U.map (algebraMap V K) = (fun j => algebraMap V K (a j)) →
      ∃! b, b ᵥ* U = a) : ∃ R : Matrix (Fin n) (Fin m) V, U * R = 1 := by sorry
