-- Prove2me | Theorems.hex_38.hex_c8.Thm_P2M_GlobalTheory_BSP_BK____lt_one__cc4cdd52be32
-- name    : P2M_GlobalTheory_BSP_BK____lt_one__cc4cdd52be32
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:43:20.960932+00:00
-- url     : https://prove2.me/theorems/38c82973-9f12-5c23-9b77-333c0d2f3e47
-- title:
--   P2 M Global Theory BSP BK    lt one  cc4cdd52be32: P2 M Global Theory BSP BK    lt one  cc4cdd52be32
-- statement:
--   The P2 M Global Theory BSP BK    lt one  cc4cdd52be32 construction uses the P2 M Global Theory BSP BK    lt one  cc4cdd52be32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedPeriodsDiscAinf.lean#L21-L23

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_c3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDiscStatement
import Definitions.hex_d0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeedCoeffRecurrenceStatement
import Definitions.hex_46.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedPeriodsDiscAinf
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
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP_BK____lt_one__cc4cdd52be32 {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : bk.ρ₀ < 1 := by sorry

alias «GlobalTheory».«BSP».«BK».«ρ₀_lt_one'» := P2M_GlobalTheory_BSP_BK____lt_one__cc4cdd52be32
