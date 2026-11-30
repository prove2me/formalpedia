-- Prove2me | Theorems.hex_2f.hex_34.Thm_GlobalTheory_HWL_Cmp_filt_expansion_component
-- name    : GlobalTheory.HWL.Cmp.filt_expansion_component
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:46:25.929799+00:00
-- url     : https://prove2.me/theorems/2f34904b-aa0c-5749-8cb5-dd61e7fa00df
-- title:
--   Cmp: filt expansion component
-- statement:
--   The Cmp construction uses the filt expansion component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiltrationEstimateExpansionTensorBdRComponent.lean#L192-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiltrationEstimateExpansionTensorBdRComponent.lean#L192-L433

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltrationEstimateExpansionTensorBdRComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open TensorProduct

theorem GlobalTheory.HWL.Cmp.filt_expansion_component : ∀ {G : Type} [Group G]
    [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀]
    [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B]
    [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR]
    [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR]
    [IsScalarTower Qp K₀ BdR] (PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    (T : _root_.Formalism.BasicNotions.LocLat G Qp LL O) (ι : LL →ₐ[Qp] BdR) (tS pk : BdR), IsUnit tS → tS ∈ PD.Fil 1 →
    ∀ (r w : ℕ) (z : T.V ⊗[Qp] BdR) (D : Fin r → T.V ⊗[Qp] BdR) (b : Fin r → BdR)
    (e : Fin r → PowerSeries LL) (L : ℤ → T.V ⊗[Qp] BdR),
    _root_.Formalism.BasicNotions.mulVR T (tS ^ w) z - ∑ j, _root_.Formalism.BasicNotions.mulVR T (b j) (D j) ∈ _root_.Formalism.BasicNotions.compKer T ι →
    (∀ (j : Fin r) (m : ℕ), b j - ∑ k ∈ Finset.range m, ι (PowerSeries.coeff k (e j)) * tS ^ k ∈
      PD.Fil (m : ℤ)) →
    (∀ k : ℤ, L k - ∑ j, _root_.GlobalTheory.HWL.Cmp.cz (e j) (k + (w : ℤ)) • D j ∈ _root_.Formalism.BasicNotions.compKer T ι) →
    ∀ a : ℕ, (∀ k : ℤ, k < -(a : ℤ) → L k = 0) → ∃ c : ℤ, ∀ M : ℕ,
      _root_.Formalism.BasicNotions.mulVR T (tS ^ a) (_root_.Formalism.BasicNotions.mulVR T pk z) -
        _root_.Formalism.BasicNotions.mulVR T pk (∑ k ∈ Finset.range M, _root_.Formalism.BasicNotions.mulVR T (tS ^ k) (L ((k : ℤ) - (a : ℤ)))) ∈
      _root_.Formalism.BasicNotions.compKer T ι ⊔ _root_.Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := T.V) ((M : ℤ) - c) := by sorry
