-- Prove2me | Theorems.hex_33.hex_54.Thm_GlobalTheory_GeoActCompare_factor_resI
-- name    : GlobalTheory.GeoActCompare.factor_resI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:48:47.973661+00:00
-- url     : https://prove2.me/theorems/33543b51-f874-5b3d-9ddb-7dc505967fd6
-- title:
--   Geo Act Compare: factor res I
-- statement:
--   The Geo Act Compare construction uses the factor res I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L50-L54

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

theorem GlobalTheory.GeoActCompare.factor_resI {I J : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I ≤ J) (s : Formalism.L2.Herm.intAf F E) :
    Ideal.Quotient.factor h (resI F I hI s) = resI F J hJ s := by sorry
