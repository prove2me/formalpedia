-- Prove2me | Theorems.hex_15.hex_59.Thm_GlobalTheory_BSP_exists_toDisc_eq_of_extends_norm_le_one
-- name    : GlobalTheory.BSP.exists_toDisc_eq_of_extends_norm_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:19.445343+00:00
-- url     : https://prove2.me/theorems/1559ed8c-9e5b-52a1-a899-5e29b61b609d
-- title:
--   BSP: exists to Disc eq of extends norm le one
-- statement:
--   The BSP construction uses the exists to Disc eq of extends norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBaseEqOfClosedDiscExtendsNormLeOne.lean#L18-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBaseEqOfClosedDiscExtendsNormLeOne.lean#L18-L71

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_b2.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscBoundedFunctionIsPowerSeriesStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopologicalBasisBasicFactsStatement
import Definitions.hex_95.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClosedDiscExtensionOfPowDvdStatement
import Definitions.hex_68.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBaseEqOfClosedDiscExtendsNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.exists_toDisc_eq_of_extends_norm_le_one : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (A : Type)
    [CommRing A] (s : bk.S →+* A) (ι : Type), TopBasis s bk.J ι → ∀ ρ : ℝ≥0, 0 < ρ → ρ < 1 →
    ∀ y : Disc l (s X) ρ, (∀ ρ₁ : ℝ≥0, ρ₁ < 1 → ∃ (ρ' : ℝ≥0) (R : Disc l (s X) ρ' →+* Disc l (s X) ρ)
      (y' : Disc l (s X) ρ'), ρ₁ ≤ ρ' ∧ ρ ≤ ρ' ∧ ρ' < 1 ∧ IsDiscMap (RingHom.id A) R ∧ R y' = y ∧ ‖y'‖ ≤ 1) →
    ∃ a, toDisc l (s X) ρ a = y := by sorry
