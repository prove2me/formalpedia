-- Prove2me | Theorems.hex_27.hex_00.Thm_P2M_GlobalTheory_GlobalSectionsBijection_to__bij_4962f1b911af
-- name    : P2M_GlobalTheory_GlobalSectionsBijection_to__bij_4962f1b911af
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:01.328876+00:00
-- url     : https://prove2.me/theorems/270029fa-cf17-5b00-b567-4c2dc903e2d3
-- title:
--   P2 M Global Theory Global Sections Bijection to  bij 4962f1b911af: P2 M Global Theory Global Sections Bijection to  bij 4962f1b911af
-- statement:
--   The P2 M Global Theory Global Sections Bijection to  bij 4962f1b911af construction uses the P2 M Global Theory Global Sections Bijection to  bij 4962f1b911af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatioLocalFunctionsGeometricFibreDescendsBase.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatioLocalFunctionsGeometricFibreDescendsBase.lean#L11-L12

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory GlobalTheory.GlobalSectionsBijection

theorem P2M_GlobalTheory_GlobalSectionsBijection_to__bij_4962f1b911af (S : Type) [CommRing S] : Function.Bijective (toΓ S) := by sorry

alias «GlobalTheory».«GlobalSectionsBijection».«toΓ_bij» := P2M_GlobalTheory_GlobalSectionsBijection_to__bij_4962f1b911af
