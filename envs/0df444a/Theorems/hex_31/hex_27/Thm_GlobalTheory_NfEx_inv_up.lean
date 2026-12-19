-- Prove2me | Theorems.hex_31.hex_27.Thm_GlobalTheory_NfEx_inv_up
-- name    : GlobalTheory.NfEx.inv_up
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:20:56.286304+00:00
-- url     : https://prove2.me/theorems/31274b0c-c786-529b-9dce-d65649bec4fe
-- title:
--   Nf Ex: inv up
-- statement:
--   The Nf Ex construction uses the inv up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L21-L41

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsExtra
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUpperTriangularConjIntegralCompactStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedOfLevelAwayInertiaCharactersStatement
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRootsStatement
import Definitions.hex_c2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleRestrictionOfIsoStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.NfEx

theorem GlobalTheory.NfEx.inv_up {k : Type} [Field k] (B : GL (Fin 2) k) (hB : (B : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ((B⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
    (B : Matrix (Fin 2) (Fin 2) k) 0 0 * ((B⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := by sorry
