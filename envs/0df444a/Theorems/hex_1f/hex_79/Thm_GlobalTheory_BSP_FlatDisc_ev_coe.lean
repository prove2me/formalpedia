-- Prove2me | Theorems.hex_1f.hex_79.Thm_GlobalTheory_BSP_FlatDisc_ev_coe
-- name    : GlobalTheory.BSP.FlatDisc.ev_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:13.465484+00:00
-- url     : https://prove2.me/theorems/1f7933fd-0a87-58ec-9a6e-9211d436af7e
-- title:
--   Flat Disc: ev coe
-- statement:
--   The Flat Disc construction uses the ev coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinFlatRadiusIdealFacts.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinFlatRadiusIdealFacts.lean#L28-L35

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.FlatDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem GlobalTheory.BSP.FlatDisc.ev_coe (bk : BK K) (p : Polynomial (Wq l bk.a)) :
    bk.ev (p : bk.S) = p.eval₂ (bk.ev.comp (C (R := Wq l bk.a))) (bk.ev X) := by sorry
