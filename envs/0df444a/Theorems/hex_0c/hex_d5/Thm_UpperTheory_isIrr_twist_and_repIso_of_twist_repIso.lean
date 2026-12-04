-- Prove2me | Theorems.hex_0c.hex_d5.Thm_UpperTheory_isIrr_twist_and_repIso_of_twist_repIso
-- name    : UpperTheory.isIrr_twist_and_repIso_of_twist_repIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:36:13.203821+00:00
-- url     : https://prove2.me/theorems/0cd594a0-9bf1-5082-ba23-62ff170bd5ef
-- title:
--   Upper Theory: is Irr twist and rep Iso of twist rep Iso
-- statement:
--   The Upper Theory construction uses the is Irr twist and rep Iso of twist rep Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsIrrTwistAndRepIsoOfTwistRepIso.lean#L4-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsIrrTwistAndRepIsoOfTwistRepIso.lean#L4-L21

import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_6b.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsIrrTwistAndRepIsoOfTwistRepIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.isIrr_twist_and_repIso_of_twist_repIso :
    ∀ (Γ k : Type) [Group Γ] [Field k] (n : ℕ) (χ : Γ →* kˣ), (∀ r : Γ →* GL (Fin n) k, IsIrr r → IsIrr (tw r χ)) ∧ ∀ r r' : Γ →* GL (Fin n) k, RepIso (tw r χ) (tw r' χ) → RepIso r r' := by sorry
