-- Prove2me | Theorems.hex_48.hex_0b.Thm_UpperTheory_Gal_TypesAndIwahori_suppOfType_of
-- name    : UpperTheory.Gal.TypesAndIwahori.suppOfType_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:43:10.415847+00:00
-- url     : https://prove2.me/theorems/480b1562-3668-5233-8f2e-67ad00741756
-- title:
--   Types And Iwahori: supp Of Type of
-- statement:
--   The Types And Iwahori construction uses the supp Of Type of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/SuppOfTypeOf.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/SuppOfTypeOf.lean#L23-L35

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_45.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_SuppOfTypeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori

theorem UpperTheory.Gal.TypesAndIwahori.suppOfType_of (L : Loc) (h1 : TypeToIw) : SuppOfType := by sorry
