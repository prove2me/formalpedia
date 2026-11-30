-- Prove2me | Theorems.hex_09.hex_9a.Thm_GlobalTheory_DeRhamSplit_finrank_DdR_finsum
-- name    : GlobalTheory.DeRhamSplit.finrank_DdR_finsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:34:20.334674+00:00
-- url     : https://prove2.me/theorems/099a5a9e-c142-4269-977e-0152c21afefe
-- title:
--   De Rham Split: finrank Dd R finsum
-- statement:
--   The De Rham Split construction uses the finrank Dd R finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankDdRFinsum.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankDdRFinsum.lean#L205-L212

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSplit
open Module TensorProduct
open Formalism.WeaklyAdmissibleFiltrations
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem GlobalTheory.DeRhamSplit.finrank_DdR_finsum [FiniteDimensional Qp K] (hcard : Nat.card (K →ₐ[Qp] LL) = finrank Qp K)
    [FiniteDimensional LL ↥(DdR PD ρ)] (a : ℤ) :
    finrank LL ↥(DdR PD ρ) = ∑ᶠ τ : K →ₐ[Qp] LL, finrank LL ↥(DdRE PD ρ τ) ∧
    finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) a) =
      ∑ᶠ τ : K →ₐ[Qp] LL, finrank LL ↥(FildR PD ρ τ a) := by sorry
