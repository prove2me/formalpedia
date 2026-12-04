-- Prove2me | Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_FullLevel_full_of_span
-- name    : GlobalTheory.NL.FullLevel.full_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:40:45.136568+00:00
-- url     : https://prove2.me/theorems/422ff9a4-2caa-5ec7-aac1-b50ca152377b
-- title:
--   Full Level: full of span
-- statement:
--   The Full Level construction uses the full of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L176-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L176-L239

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O) (ι : LL →ₐ[Qp] BdR)

theorem GlobalTheory.NL.FullLevel.full_of_span {X : Type} (D : Submodule LL (T.V ⊗[Qp] B)) [Module.Finite LL D]
    (hD : Module.finrank LL D = Module.finrank LL T.V) (ex : X → ℤ → T.V ⊗[Qp] B)
    (hmem : ∀ x k, ex x k ∈ D) (hsupp : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (t : BdR) (ht : IsUnit t) (ev : PowerSeries LL →+* BdR)
    (hev : ∀ (f : PowerSeries LL) (M : ℕ),
      ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k ∈ PD.Fil (M : ℤ))
    (Ψ : X → T.V ⊗[Qp] BdR)
    (hspan : ∀ z ∈ FilV PD (LL := LL) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → BdR) (x : Fin m → X),
      z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι)
    (hΨ : ∀ (x : X) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex x r = 0) → ∃ c : ℤ, ∀ M : ℕ,
      mulVR T (t ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (t ^ r)
        (ιV PD (LL := LL) (V := T.V) (ex x ((r : ℤ) - (a : ℤ)))) ∈
        compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) ((M : ℤ) - c)) :
    Full D (latSpan ex) := by sorry
