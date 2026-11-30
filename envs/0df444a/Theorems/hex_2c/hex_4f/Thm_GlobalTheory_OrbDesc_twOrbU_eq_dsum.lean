-- Prove2me | Theorems.hex_2c.hex_4f.Thm_GlobalTheory_OrbDesc_twOrbU_eq_dsum
-- name    : GlobalTheory.OrbDesc.twOrbU_eq_dsum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:52.134155+00:00
-- url     : https://prove2.me/theorems/2c4f755b-ad4a-51d7-8e03-9f3f5abef150
-- title:
--   Orb Desc: tw Orb U eq dsum
-- statement:
--   The Orb Desc construction uses the tw Orb U eq dsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L32-L45

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerSeparableCommutative
import Definitions.hex_ed.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLeviStatement
import Definitions.hex_d5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetVolumeWeightedSumConjStatement
import Definitions.hex_04.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumVanishesOfParabolicSums
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSumsStatement
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroCentralizerParabolicCosetStabilizeStatement
import Definitions.hex_c1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZeroStatement
import Definitions.hex_ba.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBlockUpperUnipotentRadicalStatement
import Definitions.hex_cb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbUEqZeroOfCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.twOrbU_eq_dsum {G : Type} [Group G] (K0 U : Subgroup G) (γ : G) (f : G → ℂ)
    (hbi : ∀ k ∈ K0, ∀ k' ∈ K0, ∀ g, f (k * g * k') = f g) :
    GlobalTheory.LKLoc.twOrbU (MonoidHom.id G) K0 γ U f =
      GlobalTheory.OrbDesc.dsum (GlobalTheory.BCT.twCent (MonoidHom.id G) γ) K0 U (fun x => f (x⁻¹ * γ * x)) := by sorry
