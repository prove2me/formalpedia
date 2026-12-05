-- Prove2me | Theorems.hex_34.hex_92.Thm_GlobalTheory_TateDualFil_descend
-- name    : GlobalTheory.TateDualFil.descend
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:40:55.096662+00:00
-- url     : https://prove2.me/theorems/3492c65a-93da-5f7e-8171-e2a034180b4b
-- title:
--   Tate Dual Fil: descend
-- statement:
--   The Tate Dual Fil construction uses the descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L120-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L120-L164

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChangeStatement
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplitting
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateDualFil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']

theorem GlobalTheory.TateDualFil.descend (L : Type) [Field L] [Algebra Qp L] [Algebra LL L] [IsScalarTower Qp LL L]
    [FiniteDimensional LL L] [FiniteDimensional LL V] [FiniteDimensional LL V']
    (H : ∀ (W : Type) [AddCommGroup W] [Module L W] [Module Qp W] [IsScalarTower Qp L W]
      [FiniteDimensional L W] (σ : Representation L G W)
      (W' : Type) [AddCommGroup W'] [Module L W'] [Module Qp W'] [IsScalarTower Qp L W']
      [FiniteDimensional L W'] (σ' : Representation L G W') (n : W →ₗ[L] W' →ₗ[L] L),
      Function.Bijective n → (∀ g x y, n (σ g x) (σ' g y) = ((cycLL PD L g : Lˣ) : L) * n x y) →
      IsDR PD σ → IsDR PD σ' ∧
        finrank L ↥(DdR PD σ' ⊓ FilV PD (LL := L) (V := W') 0) +
          finrank L ↥(DdR PD σ ⊓ FilV PD (LL := L) (V := W) 0) = finrank L ↥(DdR PD σ))
    (ρ : Representation LL G V) (ρ' : Representation LL G V') (m : V →ₗ[LL] V' →ₗ[LL] LL)
    (h : IsDR PD ρ) (hm : IsDual1 PD ρ ρ' m) :
    IsDR PD ρ' ∧
      finrank LL ↥(DdR PD ρ' ⊓ FilV PD (LL := LL) (V := V') 0) +
        finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) = finrank LL ↥(DdR PD ρ) := by sorry
