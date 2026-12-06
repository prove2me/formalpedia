-- Prove2me | Theorems.hex_0e.hex_c9.Thm_GlobalTheory_BSP_envelopes_topBasis
-- name    : GlobalTheory.BSP.envelopes_topBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:30.98419+00:00
-- url     : https://prove2.me/theorems/0ec98b63-cdd0-5baa-8198-91203d48f0f9
-- title:
--   BSP: envelopes top Basis
-- statement:
--   The BSP construction uses the envelopes top Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopesAdicTopologicalBasis.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopesAdicTopologicalBasis.lean#L10-L27

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicTopologicalBasisExistsCompStatement
import Definitions.hex_0a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasis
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.envelopes_topBasis : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K)
    (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X))
    (En₂ : Env bk En.Q (BK.hf En.inl bk.E) (BK.hf En.inl X)),
    Nonempty (TopBasis (BK.hf En.inl) bk.J (Digits l)) ∧
      ∃ ι : Type, Nonempty (TopBasis (BK.hf (En₂.inl.comp En.inl)) bk.J ι) := by sorry
