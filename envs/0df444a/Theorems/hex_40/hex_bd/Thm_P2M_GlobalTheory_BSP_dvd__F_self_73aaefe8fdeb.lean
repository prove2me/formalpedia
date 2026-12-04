-- Prove2me | Theorems.hex_40.hex_bd.Thm_P2M_GlobalTheory_BSP_dvd__F_self_73aaefe8fdeb
-- name    : P2M_GlobalTheory_BSP_dvd__F_self_73aaefe8fdeb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:11.933283+00:00
-- url     : https://prove2.me/theorems/40bde4ac-2087-5d74-9ba0-cf1c8628e05f
-- title:
--   P2 M Global Theory BSP dvd  F self 73aaefe8fdeb: P2 M Global Theory BSP dvd  F self 73aaefe8fdeb
-- statement:
--   The P2 M Global Theory BSP dvd  F self 73aaefe8fdeb construction uses the P2 M Global Theory BSP dvd  F self 73aaefe8fdeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisActionExtendsToAinfDiscRings.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisActionExtendsToAinfDiscRings.lean#L13-L24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionExtendsToAinfDiscRings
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

theorem P2M_GlobalTheory_BSP_dvd__F_self_73aaefe8fdeb {l : ℕ} [Fact l.Prime] (g : GQ l) (x : Per.Fl l) : x ∣ Per.σF g x := by sorry

alias «GlobalTheory».«BSP».«dvd_σF_self» := P2M_GlobalTheory_BSP_dvd__F_self_73aaefe8fdeb
