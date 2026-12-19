-- Prove2me | Theorems.hex_28.hex_7a.Thm_GlobalTheory_NfEx_up2
-- name    : GlobalTheory.NfEx.up2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:37:36.972834+00:00
-- url     : https://prove2.me/theorems/287a657e-89bb-5912-a0d5-26f165822e15
-- title:
--   Nf Ex: up2
-- statement:
--   The Nf Ex construction uses the up2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L17-L19

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsExtra
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUpperTriangularConjIntegralCompactStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedOfLevelAwayInertiaCharactersStatement
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRootsStatement
import Definitions.hex_c2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleRestrictionOfIsoStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX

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

theorem GlobalTheory.NfEx.up2 {k : Type} [Field k] (X Y Z : Matrix (Fin 2) (Fin 2) k) (hX : X 1 0 = 0) (hY : Y 1 0 = 0) (hZ : Z 1 0 = 0) :
    (X * Y * Z) 1 0 = 0 ∧ (X * Y * Z) 0 0 = X 0 0 * Y 0 0 * Z 0 0 := by sorry
