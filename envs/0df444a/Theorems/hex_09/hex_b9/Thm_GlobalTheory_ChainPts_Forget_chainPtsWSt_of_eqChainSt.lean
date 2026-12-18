-- Prove2me | Theorems.hex_09.hex_b9.Thm_GlobalTheory_ChainPts_Forget_chainPtsWSt_of_eqChainSt
-- name    : GlobalTheory.ChainPts.Forget.chainPtsWSt_of_eqChainSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:44.523981+00:00
-- url     : https://prove2.me/theorems/09b9df69-6243-55e7-a19c-ea350aa46575
-- title:
--   Forget: chain Pts WSt of eq Chain St
-- statement:
--   The Forget construction uses the chain Pts WSt of eq Chain St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPtsWStOfEqChainSt.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPtsWStOfEqChainSt.lean#L156-L166

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.CechPic GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.BundleChernComparison

theorem GlobalTheory.ChainPts.Forget.chainPtsWSt_of_eqChainSt : GlobalTheory.ChainPts.EqChainSt → GlobalTheory.ChainPts.ChainPtsWSt := by sorry
