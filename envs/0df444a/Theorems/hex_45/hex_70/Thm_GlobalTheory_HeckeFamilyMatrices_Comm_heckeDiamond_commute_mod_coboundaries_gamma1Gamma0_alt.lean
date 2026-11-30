-- Prove2me | Theorems.hex_45.hex_70.Thm_GlobalTheory_HeckeFamilyMatrices_Comm_heckeDiamond_commute_mod_coboundaries_gamma1Gamma0_alt
-- name    : GlobalTheory.HeckeFamilyMatrices.Comm.heckeDiamond_commute_mod_coboundaries_gamma1Gamma0_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:24:50.111294+00:00
-- url     : https://prove2.me/theorems/4570140c-4628-5b9e-95cf-57e031d14193
-- title:
--   Comm: hecke Diamond commute mod coboundaries gamma1 Gamma0 alt
-- statement:
--   The Comm construction uses the hecke Diamond commute mod coboundaries gamma1 Gamma0 alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDiamondCommuteModCoboundariesGamma1Gamma0.lean#L106-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDiamondCommuteModCoboundariesGamma1Gamma0.lean#L106-L222

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycleStatement
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularForm
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorPreservesModularFormGamma1InterGamma0
import Definitions.hex_c9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGam
import Definitions.hex_e2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTCoeffFormulaCommDistinctPrimes
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq
import Definitions.hex_0f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCompMul
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDiamondCommuteModCoboundariesGamma1Gamma0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Comm
open CongruenceSubgroup

theorem GlobalTheory.HeckeFamilyMatrices.Comm.heckeDiamond_commute_mod_coboundaries_gamma1Gamma0_alt : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → Odd k →
  ∀ (q q' : ℕ) (σ σ' τ τ' : SL(2, ℤ)) (d d' : ZMod N), q.Prime → ¬ q ∣ N * l → q'.Prime → ¬ q' ∣ N * l →
   IsDiam N l (q : ZMod N) σ → IsDiam N l (q' : ZMod N) σ' → IsDiam N l d τ → IsDiam N l d' τ' →
   ∀ z ∈ Z1 (Lev N l) (k - 2),
    TqZ (Lev N l) (k - 2) q σ (TqZ (Lev N l) (k - 2) q' σ' z) - TqZ (Lev N l) (k - 2) q' σ' (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    TqZ (Lev N l) (k - 2) q σ (UlZ (Lev N l) (k - 2) l z) - UlZ (Lev N l) (k - 2) l (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    TqZ (Lev N l) (k - 2) q σ (DdZ (Lev N l) (k - 2) τ z) - DdZ (Lev N l) (k - 2) τ (TqZ (Lev N l) (k - 2) q σ z) ∈ B1 (Lev N l) (k - 2) ∧
    UlZ (Lev N l) (k - 2) l (DdZ (Lev N l) (k - 2) τ z) - DdZ (Lev N l) (k - 2) τ (UlZ (Lev N l) (k - 2) l z) ∈ B1 (Lev N l) (k - 2) ∧
    DdZ (Lev N l) (k - 2) τ (DdZ (Lev N l) (k - 2) τ' z) - DdZ (Lev N l) (k - 2) τ' (DdZ (Lev N l) (k - 2) τ z) ∈ B1 (Lev N l) (k - 2) := by sorry
