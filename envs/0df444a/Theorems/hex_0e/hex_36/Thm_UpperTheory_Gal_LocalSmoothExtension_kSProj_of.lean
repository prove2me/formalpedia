-- Prove2me | Theorems.hex_0e.hex_36.Thm_UpperTheory_Gal_LocalSmoothExtension_kSProj_of
-- name    : UpperTheory.Gal.LocalSmoothExtension.kSProj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:34.885493+00:00
-- url     : https://prove2.me/theorems/0e369661-3f4b-57d5-822b-2dba04fdbab0
-- title:
--   Local Smooth Extension: k SProj of
-- statement:
--   The Local Smooth Extension construction uses the k SProj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PKSProj.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PKSProj.lean#L9-L26

import Mathlib
import Definitions.hex_69.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HodgeTraceFromLefschetzAndGroupSide
import Definitions.hex_16.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PKSProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open UpperTheory.Gal.LocalSmoothExtension
open UpperTheory.Gal.Int.Geo (KS Lv Sc)

theorem UpperTheory.Gal.LocalSmoothExtension.kSProj_of :
    ZSm → ZPr → KSProj := by sorry
