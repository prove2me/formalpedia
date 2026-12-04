-- Prove2me | Theorems.hex_01.hex_05.Thm_GlobalTheory_Cyc_InvBasis_exists_basis
-- name    : GlobalTheory.Cyc.InvBasis.exists_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:37:38.895751+00:00
-- url     : https://prove2.me/theorems/0105f664-fc71-5fd6-b73b-d5008225dd95
-- title:
--   Inv Basis: exists basis
-- statement:
--   The Inv Basis construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L150-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L150-L212

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis

theorem GlobalTheory.Cyc.InvBasis.exists_basis {K O : Type} [NormedField K] [IsUltrametricDist K] [CommRing O] {ι : Type} [Fintype ι]
    [DecidableEq ι] (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (φ : O →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1) (a : O⟦X⟧)
    (ha : γ X = PowerSeries.map φ a) (hγ : constantCoeff (γ X) = 0) (B : ℕ → ℝ) (hB0 : 1 ≤ B 0)
    (hB : Monotone B) (hu : ∀ n, n ≠ 0 → coeff 1 (γ X) ^ n ≠ 1)
    (hBu : ∀ n, B n ≤ ‖1 - coeff 1 (γ X) ^ (n + 1)‖ * B (n + 1))
    (G : Matrix ι ι O⟦X⟧) (hG : G.map constantCoeff = 1) :
    ∃ U V : Matrix ι ι K⟦X⟧, U * V = 1 ∧ U.map constantCoeff = 1 ∧
      G.map (PowerSeries.map φ) * U.map γ = U ∧
      (∀ c : ι → K⟦X⟧, (G.map (PowerSeries.map φ)).mulVec (fun i => γ (c i)) = c →
        c = U.mulVec fun i => C (constantCoeff (c i))) ∧
      ∀ i j n, ‖coeff n (U i j)‖ ≤ B n ∧ ‖coeff n (V i j)‖ ≤ B n := by sorry
