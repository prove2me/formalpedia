-- Prove2me | Theorems.hex_2a.hex_0b.Thm_GlobalTheory_LKGeo_exists_inAf_add_nsmul_of_mem_laHat
-- name    : GlobalTheory.LKGeo.exists_inAf_add_nsmul_of_mem_laHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:12.057164+00:00
-- url     : https://prove2.me/theorems/2a0b52c3-e8d6-5ce9-a8b9-c223f29913a5
-- title:
--   LKGeo: exists in Af add nsmul of mem la Hat
-- statement:
--   The LKGeo construction uses the exists in Af add nsmul of mem la Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionEqLatticeVectorAddNsmul.lean#L125-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionEqLatticeVectorAddNsmul.lean#L125-L150

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo

theorem GlobalTheory.LKGeo.exists_inAf_add_nsmul_of_mem_laHat : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (n : ℕ), 0 < n → n.Coprime p →
    ∀ v ∈ LaHat D, ∃ (x : D.La) (w : TensorProduct ℚ (AfP p) (VQ D)), w ∈ LaHat D ∧ v = inAf D x + n • w := by sorry
