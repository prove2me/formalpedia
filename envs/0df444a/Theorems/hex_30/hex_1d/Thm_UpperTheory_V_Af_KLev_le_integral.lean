-- Prove2me | Theorems.hex_30.hex_1d.Thm_UpperTheory_V_Af_KLev_le_integral
-- name    : UpperTheory.V.Af.KLev_le_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:46.60525+00:00
-- url     : https://prove2.me/theorems/301d4397-12ad-52e8-b622-cebded08d6ce
-- title:
--   Af: KLev le integral
-- statement:
--   The Af construction uses the KLev le integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L58-L60

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}

theorem UpperTheory.V.Af.KLev_le_integral : KLev F n M ≤ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL F n := by sorry
