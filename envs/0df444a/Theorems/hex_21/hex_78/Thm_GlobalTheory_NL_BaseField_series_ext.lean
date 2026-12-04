-- Prove2me | Theorems.hex_21.hex_78.Thm_GlobalTheory_NL_BaseField_series_ext
-- name    : GlobalTheory.NL.BaseField.series_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:34:49.467477+00:00
-- url     : https://prove2.me/theorems/21782440-4775-5765-a74d-5c84e3c0e861
-- title:
--   Base Field: series ext
-- statement:
--   The Base Field construction uses the series ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeSpan.lean#L46-L56

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField

theorem GlobalTheory.NL.BaseField.series_ext {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (f g : PowerSeries O →ₐ[O] R) (π : R)
    (hf : f PowerSeries.X = π) (hg : g PowerSeries.X = π) (hsep : ∀ x : R, (∀ k : ℕ, π ^ k ∣ x) → x = 0)
    (a : PowerSeries O) : f a = g a := by sorry
