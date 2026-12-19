-- Prove2me | Theorems.hex_3d.hex_1a.Thm_UpperTheory_Gal_LocD_locDesc_of
-- name    : UpperTheory.Gal.LocD.locDesc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T09:51:17.231228+00:00
-- url     : https://prove2.me/theorems/3d1aec21-28ab-5f9e-b728-069405dbf076
-- title:
--   Loc D: loc Desc of
-- statement:
--   The Loc D construction uses the loc Desc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/LocDescOf.lean#L64-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/LocDescOf.lean#L64-L105

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Definitions.hex_1a.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnMixed
import Definitions.hex_78.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_JacquetBorelNontrivialOfCharacterSupport
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportOfPrincipalSeriesSubquotient
import Definitions.hex_72.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSegmentRepLengthOneUnramified
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjective
import Definitions.hex_1e.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_LocDescOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD

theorem UpperTheory.Gal.LocD.locDesc_of (hS : Scalar) (hT : TracePow) : LocDesc := by sorry
