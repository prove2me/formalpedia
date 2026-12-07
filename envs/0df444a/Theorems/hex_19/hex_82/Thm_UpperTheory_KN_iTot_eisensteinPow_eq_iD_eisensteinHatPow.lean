-- Prove2me | Theorems.hex_19.hex_82.Thm_UpperTheory_KN_iTot_eisensteinPow_eq_iD_eisensteinHatPow
-- name    : UpperTheory.KN.iTot_eisensteinPow_eq_iD_eisensteinHatPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:57.828326+00:00
-- url     : https://prove2.me/theorems/198271cf-b91f-50b6-aa27-b88aa431d9d3
-- title:
--   KN: i Tot eisenstein Pow eq i D eisenstein Hat Pow
-- statement:
--   The KN construction uses the i Tot eisenstein Pow eq i D eisenstein Hat Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ITotEisensteinPowEqIDEisensteinHatPow.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ITotEisensteinPowEqIDEisensteinHatPow.lean#L8-L15

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ITotEisensteinPowEqIDEisensteinHatPow
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.KN.iTot_eisensteinPow_eq_iD_eisensteinHatPow :
    ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (β : ℕ), toOD l ↥(OL LL) (ϖ.iTot (thetaW a LL) ↥LL.1 (fun _ => ⟨E ↥LL.1 l e ^ β, pow_mem (E_mem l e _) β⟩)) = ϖ.iD (thetaW a LL) ↥LL.1 (fun _ => Ehat ↥(OL LL) ↥LL.1 l e) ^ β := by sorry
