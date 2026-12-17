-- Prove2me | Theorems.hex_39.hex_0a.Thm_GlobalTheory_MassConst_integral_chern_forms_family_invariant
-- name    : GlobalTheory.MassConst.integral_chern_forms_family_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:57:54.898483+00:00
-- url     : https://prove2.me/theorems/390a32b6-ab8e-580c-97f8-738cdbf6e220
-- title:
--   Mass Const: integral chern forms family invariant
-- statement:
--   The Mass Const construction uses the integral chern forms family invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L42-L52

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsInvariantUnderMetricChange
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.MassConst
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.MassConst.integral_chern_forms_family_invariant {M : Man e} (K : Calc M) (w : Fin e → K.V) (f : Fin e → M.Fun) (a : ℝ)
    (hf : ∀ i, M.Smooth (f i)) :
    M.int (fun i => K.c1 (w i + K.ar (f i))) (fun _ _ => a) = M.int (fun i => K.c1 (w i)) (fun _ _ => a) := by sorry
