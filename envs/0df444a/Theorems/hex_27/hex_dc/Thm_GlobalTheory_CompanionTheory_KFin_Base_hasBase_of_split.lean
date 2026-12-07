-- Prove2me | Theorems.hex_27.hex_dc.Thm_GlobalTheory_CompanionTheory_KFin_Base_hasBase_of_split
-- name    : GlobalTheory.CompanionTheory.KFin.Base.hasBase_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:30.928483+00:00
-- url     : https://prove2.me/theorems/27dca876-a247-5baa-93b4-f734ca65d593
-- title:
--   Base: has Base of split
-- statement:
--   The Base construction uses the has Base of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianHasBase.lean#L84-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianHasBase.lean#L84-L176

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterionStatement
import Definitions.hex_51.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOneStatement
import Definitions.hex_62.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrderFgIdealProductStatement
import Definitions.hex_a9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeRankOneSplitStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
import Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
import Definitions.hex_c5.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalTensorProductSwapStatement
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBase
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Base

theorem GlobalTheory.CompanionTheory.KFin.Base.hasBase_of_split {k R : Type} [Field k] [CommRing R] (O : ValuationSubring k) (φ : R ≃+* k × k) (c : R →+* R)
    (𝔬 : Subring R) (hc : ∀ r, φ (c r) = (φ r).swap) (h𝔬 : ∀ r, r ∈ 𝔬 ↔ (φ r).1 ∈ O ∧ (φ r).2 ∈ O) : HasBase c 𝔬 := by sorry
