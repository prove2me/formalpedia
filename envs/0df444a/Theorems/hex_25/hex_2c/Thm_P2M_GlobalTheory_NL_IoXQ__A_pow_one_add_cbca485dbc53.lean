-- Prove2me | Theorems.hex_25.hex_2c.Thm_P2M_GlobalTheory_NL_IoXQ__A_pow_one_add_cbca485dbc53
-- name    : P2M_GlobalTheory_NL_IoXQ__A_pow_one_add_cbca485dbc53
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:35:02.417161+00:00
-- url     : https://prove2.me/theorems/252c63e6-0111-53ff-9fb0-cc6a58e17c04
-- title:
--   P2 M Global Theory NL Io XQ  A pow one add cbca485dbc53: P2 M Global Theory NL Io XQ  A pow one add cbca485dbc53
-- statement:
--   The P2 M Global Theory NL Io XQ  A pow one add cbca485dbc53 construction uses the P2 M Global Theory NL Io XQ  A pow one add cbca485dbc53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L33-L37

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_GlobalTheory_NL_IoXQ__A_pow_one_add_cbca485dbc53 (W : LocWach PD LL O v n) (k : ℕ) :
    (W.φA ^ k) (1 + letπ) = (1 + letπ) ^ (PD.p ^ k) := by sorry

alias «GlobalTheory».«NL».«IoXQ».«φA_pow_one_add» := P2M_GlobalTheory_NL_IoXQ__A_pow_one_add_cbca485dbc53
