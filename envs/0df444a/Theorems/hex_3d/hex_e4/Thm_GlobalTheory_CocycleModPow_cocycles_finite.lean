-- Prove2me | Theorems.hex_3d.hex_e4.Thm_GlobalTheory_CocycleModPow_cocycles_finite
-- name    : GlobalTheory.CocycleModPow.cocycles_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:48:40.94385+00:00
-- url     : https://prove2.me/theorems/3de4628c-6e02-521c-8293-832356d61634
-- title:
--   Cocycle Mod Pow: cocycles finite
-- statement:
--   The Cocycle Mod Pow construction uses the cocycles finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLatticeCocyclesModUniformizerPow.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLatticeCocyclesModUniformizerPow.lean#L15-L52

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2LocalStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLatticeCocyclesModUniformizerPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.CocycleModPow

theorem GlobalTheory.CocycleModPow.cocycles_finite (hT : Formalism.GaloisCohomology.LocalTateDualityK) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (r : ℕ) (M : Type) [AddCommGroup M] [Finite M] (a : ↥(GK K) → M →+ M) (h1 : ∀ m, a 1 m = m)
    (hmul : ∀ g h m, a (g * h) m = a g (a h m)) (hr : ∀ m : M, l ^ r • m = 0)
    (hlc : ∀ m, IsLocallyConstant fun g => a g m) :
    {c : ↥(GK K) → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.Finite := by sorry
