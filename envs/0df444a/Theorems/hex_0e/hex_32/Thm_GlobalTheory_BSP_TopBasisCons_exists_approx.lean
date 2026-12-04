-- Prove2me | Theorems.hex_0e.hex_32.Thm_GlobalTheory_BSP_TopBasisCons_exists_approx
-- name    : GlobalTheory.BSP.TopBasisCons.exists_approx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:19:40.773606+00:00
-- url     : https://prove2.me/theorems/0e32c8e1-e7e3-5813-b88f-a878325194ed
-- title:
--   Top Basis Cons: exists approx
-- statement:
--   The Top Basis Cons construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfSpanOfStrict.lean#L132-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicTopologicalBasisOfSpanOfStrict.lean#L132-L181

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}

theorem GlobalTheory.BSP.TopBasisCons.exists_approx (hS : IsPrecomplete I S) (g : ℕ → A → ι →₀ S)
    (hg1 : ∀ n y, y ∈ (I ^ n).map s → ∀ i, g n y i ∈ I ^ n)
    (hg2 : ∀ n y, y ∈ (I ^ n).map s → y - (g n y).sum (fun i c => s c * b i) ∈ (I ^ (n + 1)).map s) (x : A) :
    ∃ f, Approx s I b x f := by sorry
