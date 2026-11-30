-- Prove2me | Theorems.hex_09.hex_df.Thm_GlobalTheory_GeoActCompare_resI_eq_mk_iff
-- name    : GlobalTheory.GeoActCompare.resI_eq_mk_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:34.609703+00:00
-- url     : https://prove2.me/theorems/09df7ee7-a80e-578e-a99d-9698626bbd13
-- title:
--   Geo Act Compare: res I eq mk iff
-- statement:
--   The Geo Act Compare construction uses the res I eq mk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L44-L46

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}

theorem GlobalTheory.GeoActCompare.resI_eq_mk_iff (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) (s : Formalism.L2.Herm.intAf F E) (a : 𝓞 E) :
    resI F I hI s = Ideal.Quotient.mk I a ↔ s - oToS F E a ∈ idS F I := by sorry
