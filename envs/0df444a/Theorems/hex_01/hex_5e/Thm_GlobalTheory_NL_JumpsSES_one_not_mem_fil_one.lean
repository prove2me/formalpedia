-- Prove2me | Theorems.hex_01.hex_5e.Thm_GlobalTheory_NL_JumpsSES_one_not_mem_fil_one
-- name    : GlobalTheory.NL.JumpsSES.one_not_mem_fil_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:45.146357+00:00
-- url     : https://prove2.me/theorems/015e49d7-3433-5cd4-9bc5-f6f7a108738d
-- title:
--   Jumps SES: one not mem fil one
-- statement:
--   The Jumps SES construction uses the one not mem fil one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneNotMemFilOne.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneNotMemFilOne.lean#L27-L31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_de.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsJumpVIffOfExactCrystallineLatticesStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.JumpsSES
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]

theorem GlobalTheory.NL.JumpsSES.one_not_mem_fil_one : (1 : BdR) ∉ PD.Fil 1 := by sorry
