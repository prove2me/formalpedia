-- Prove2me | Theorems.hex_3b.hex_f4.Thm_GlobalTheory_Cyc_InvBasis_norm_sol_le
-- name    : GlobalTheory.Cyc.InvBasis.norm_sol_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:28.832096+00:00
-- url     : https://prove2.me/theorems/3bf442b7-d499-5574-95a1-0aed91f2ce5f
-- title:
--   Inv Basis: norm sol le
-- statement:
--   The Inv Basis construction uses the norm sol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L111-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L111-L135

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
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (G : Matrix ι ι K⟦X⟧)

theorem GlobalTheory.Cyc.InvBasis.norm_sol_le (hγ : constantCoeff (γ X) = 0) (hG : G.map constantCoeff = 1)
    (hint : ∀ i j n d, ‖coeff n (G i j * γ X ^ d)‖ ≤ 1) (B : ℕ → ℝ) (hB0 : 1 ≤ B 0) (hB : Monotone B)
    (hu : ∀ n, coeff 1 (γ X) ^ (n + 1) ≠ 1)
    (hBu : ∀ n, B n ≤ ‖1 - coeff 1 (γ X) ^ (n + 1)‖ * B (n + 1))
    (c : ι → K⟦X⟧) (h0 : ∀ i, ‖constantCoeff (c i)‖ ≤ 1)
    (hc : G.mulVec (fun j => γ (c j)) = c) (n : ℕ) : ∀ i, ‖coeff n (c i)‖ ≤ B n := by sorry
