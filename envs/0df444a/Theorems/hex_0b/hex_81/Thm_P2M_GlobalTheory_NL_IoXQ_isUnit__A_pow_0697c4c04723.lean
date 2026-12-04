-- Prove2me | Theorems.hex_0b.hex_81.Thm_P2M_GlobalTheory_NL_IoXQ_isUnit__A_pow_0697c4c04723
-- name    : P2M_GlobalTheory_NL_IoXQ_isUnit__A_pow_0697c4c04723
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:55.439973+00:00
-- url     : https://prove2.me/theorems/0b81aac1-7a79-5011-8a6d-e4cb480ab72b
-- title:
--   P2 M Global Theory NL Io XQ is Unit  A pow 0697c4c04723: P2 M Global Theory NL Io XQ is Unit  A pow 0697c4c04723
-- statement:
--   The P2 M Global Theory NL Io XQ is Unit  A pow 0697c4c04723 construction uses the P2 M Global Theory NL Io XQ is Unit  A pow 0697c4c04723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L47-L53

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_GlobalTheory_NL_IoXQ_isUnit__A_pow_0697c4c04723 (W : LocWach PD LL O v n) {a : LetA O n} (ha : IsUnit (algebraMap _ W.EE a)) (k : ℕ) :
    IsUnit (algebraMap _ W.EE ((W.φA ^ k) a)) := by sorry

alias «GlobalTheory».«NL».«IoXQ».«isUnit_φA_pow» := P2M_GlobalTheory_NL_IoXQ_isUnit__A_pow_0697c4c04723
