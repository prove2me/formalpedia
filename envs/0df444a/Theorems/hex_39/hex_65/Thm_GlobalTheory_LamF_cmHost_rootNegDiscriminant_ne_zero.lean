-- Prove2me | Theorems.hex_39.hex_65.Thm_GlobalTheory_LamF_cmHost_rootNegDiscriminant_ne_zero
-- name    : GlobalTheory.LamF.cmHost_rootNegDiscriminant_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:05.373149+00:00
-- url     : https://prove2.me/theorems/39652ad9-c9a0-5ead-93a1-2770a864dc92
-- title:
--   Lam F: cm Host root Neg Discriminant ne zero
-- statement:
--   The Lam F construction uses the cm Host root Neg Discriminant ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmHostRootNegDiscriminantNeNegSelf.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmHostRootNegDiscriminantNeNegSelf.lean#L15-L20

import Mathlib
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LamF.cmHost_rootNegDiscriminant_ne_zero (H : Host E) : H.rt0 ≠ 0 := by sorry
