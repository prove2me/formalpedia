-- Prove2me | Theorems.hex_08.hex_cb.Thm_GlobalTheory_AdelicSim_invSys
-- name    : GlobalTheory.AdelicSim.invSys
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:07:40.094052+00:00
-- url     : https://prove2.me/theorems/08cb110b-36f0-5cf0-b39e-5087ac40545f
-- title:
--   Adelic Sim: inv Sys
-- statement:
--   The Adelic Sim construction uses the inv Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeActionAdelicLattice.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeActionAdelicLattice.lean#L50-L57

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_d0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdeleLimitCompatibleIntSystemStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseAdeleAwayFromPOfUnitCongruencesStatement
import Definitions.hex_90.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDivisibleInLattice
import Definitions.hex_9c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicEndomorphismLattice
import Definitions.hex_6d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleInverseSystemLatticeMapsStatement
import Definitions.hex_3a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupAlgebraActionOfCommuteOrderStatement
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGroupAlgebraActionInjectiveStatement
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPairingVanishes
import Definitions.hex_1f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingAdjointInvolution
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePairingIntegral
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Theorems.hex_79.hex_f8.Thm_GlobalTheory_InvSys_invSys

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
open scoped TensorProduct
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicSim
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.AdelicSim.invSys (D : Datum p) (g : ℕ → D.La →+ D.La)
    (hg : ∀ n m : ℕ, 0 < n → 0 < m → (n * m).Coprime p → ∀ x, ∃ z, g (n * m) x = g n x + n • z)
    (hsurj : ∀ n, 0 < n → n.Coprime p → ∀ x, ∃ y z, g n y = x + n • z)
    (hinj : ∀ n, 0 < n → n.Coprime p → ∀ x z, g n x = n • z → ∃ w, x = n • w) :
    ∃ g' : ℕ → D.La →+ D.La,
      (∀ n m : ℕ, 0 < n → 0 < m → (n * m).Coprime p → ∀ x, ∃ z, g' (n * m) x = g' n x + n • z) ∧
      (∀ n, 0 < n → n.Coprime p → ∀ x, ∃ z, g n (g' n x) = x + n • z) ∧
      (∀ n, 0 < n → n.Coprime p → ∀ x, ∃ z, g' n (g n x) = x + n • z) := by sorry
