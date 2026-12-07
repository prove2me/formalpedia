-- Prove2me | Theorems.hex_1a.hex_8c.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_exFld
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.exFld
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:57:56.926884+00:00
-- url     : https://prove2.me/theorems/1a8cfc12-b259-509e-938c-58d8606d615f
-- title:
--   Unramified From Splitting Criterion: ex Fld
-- statement:
--   The Unramified From Splitting Criterion construction uses the ex Fld property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NormalOfComm.lean#L71-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NormalOfComm.lean#L71-L149

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmSubfieldsCompositumClosed
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_ad.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NormalOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open scoped commutatorElement
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.exFld : ExFld := by sorry
