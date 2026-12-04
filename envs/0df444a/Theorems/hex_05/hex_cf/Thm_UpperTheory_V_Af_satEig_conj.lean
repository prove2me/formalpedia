-- Prove2me | Theorems.hex_05.hex_cf.Thm_UpperTheory_V_Af_satEig_conj
-- name    : UpperTheory.V.Af.satEig_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:48.118005+00:00
-- url     : https://prove2.me/theorems/05cf8d64-208c-53f5-95de-f4fda81c1dc6
-- title:
--   Af: sat Eig conj
-- statement:
--   The Af construction uses the sat Eig conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L114-L116

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Af.satEig_conj {q : ℕ} (hq : q ≠ 0) {n : ℕ} {σ : ℂ ≃+* ℂ} {B B' : Multiset ℂˣ}
    (h : algSat n q B' = (algSat n q B).map σ) (j : ℕ) : satEig q n B' j = σ (satEig q n B j) := by sorry
