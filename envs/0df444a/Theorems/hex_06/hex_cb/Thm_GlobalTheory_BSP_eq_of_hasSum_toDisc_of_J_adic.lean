-- Prove2me | Theorems.hex_06.hex_cb.Thm_GlobalTheory_BSP_eq_of_hasSum_toDisc_of_J_adic
-- name    : GlobalTheory.BSP.eq_of_hasSum_toDisc_of_J_adic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:05:16.199058+00:00
-- url     : https://prove2.me/theorems/06cb2cc8-edca-5f7c-935b-790b7fefbf3b
-- title:
--   BSP: eq of has Sum to Disc of J adic
-- statement:
--   The BSP construction uses the eq of has Sum to Disc of J adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfJAdicLimitEqDiscSum.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfJAdicLimitEqDiscSum.lean#L10-L47

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBaseRingToClosedDiscJPowSmall
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfJAdicLimitEqDiscSum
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
open Matrix

theorem GlobalTheory.BSP.eq_of_hasSum_toDisc_of_J_adic : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ι : Type),
    TopBasis bk.ev bk.J ι → ∀ (w : ι → Ainf l) (z t : Ainf l), HasSum (fun i => bk.iA (w i)) (bk.iA t) →
    (∀ n : ℕ, ∃ F : Finset ι, ∀ G : Finset ι, F ⊆ G → z - ∑ i ∈ G, w i ∈ (bk.J ^ n).map bk.ev) → z = t := by sorry
