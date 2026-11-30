-- Prove2me | Theorems.hex_35.hex_19.Thm_GlobalTheory_CongruenceLengthSum_length_quot_sup
-- name    : GlobalTheory.CongruenceLengthSum.length_quot_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:48:20.364717+00:00
-- url     : https://prove2.me/theorems/3519cf9b-aba2-4c5d-9f7e-9dc15ff36196
-- title:
--   Congruence Length Sum: length quot sup
-- statement:
--   The Congruence Length Sum construction uses the length quot sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CongruenceLengthFinsetSupEqSum.lean#L23-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CongruenceLengthFinsetSupEqSum.lean#L23-L65

import Mathlib
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.CongruenceLengthSum
variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]

theorem GlobalTheory.CongruenceLengthSum.length_quot_sup (T₁ T₂ S₁ S₂ : Submodule O V) (h₁ : S₁ ≤ T₁) (h₂ : S₂ ≤ T₂)
    (hd : Disjoint T₁ T₂) :
    Module.length O (↥(T₁ ⊔ T₂) ⧸ (S₁ ⊔ S₂).comap (T₁ ⊔ T₂).subtype) =
      Module.length O (↥T₁ ⧸ S₁.comap T₁.subtype) + Module.length O (↥T₂ ⧸ S₂.comap T₂.subtype) := by sorry
