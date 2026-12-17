-- Prove2me | Theorems.hex_24.hex_48.Thm_GlobalTheory_MassConst_chern_form_add_arakelov_function
-- name    : GlobalTheory.MassConst.chern_form_add_arakelov_function
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:57:49.288146+00:00
-- url     : https://prove2.me/theorems/2448496c-b61c-5694-bf7f-f08037ceffea
-- title:
--   Mass Const: chern form add arakelov function
-- statement:
--   The Mass Const construction uses the chern form add arakelov function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L36-L40

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsInvariantUnderMetricChange
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.MassConst.chern_form_add_arakelov_function {M : Man e} (K : Calc M) (w : K.V) (f : M.Fun) (hf : M.Smooth f) (σ : Fin (M.n + 1)) :
    LeviEq (M.A σ) (K.c1 (w + K.ar f) σ) (K.c1 w σ + LocPot.ofFun (f σ)) := by sorry
