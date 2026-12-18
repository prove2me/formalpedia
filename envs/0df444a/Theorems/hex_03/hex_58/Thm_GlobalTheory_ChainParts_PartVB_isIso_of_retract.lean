-- Prove2me | Theorems.hex_03.hex_58.Thm_GlobalTheory_ChainParts_PartVB_isIso_of_retract
-- name    : GlobalTheory.ChainParts.PartVB.isIso_of_retract
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:56:26.244497+00:00
-- url     : https://prove2.me/theorems/0358d3ca-b3ae-5efa-9db1-10cd17c17d3f
-- title:
--   Part VB: is Iso of retract
-- statement:
--   The Part VB construction uses the is Iso of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionVectorBundleRank.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionVectorBundleRank.lean#L19-L24

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionVectorBundleRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartVB

theorem GlobalTheory.ChainParts.PartVB.isIso_of_retract {C : Type*} [Category C] {A A' X X' : C} (f : A' ⟶ A) (g : X' ⟶ X) [IsIso g]
    (i' : A' ⟶ X') (q' : X' ⟶ A') (i : A ⟶ X) (q : X ⟶ A) (h' : i' ≫ q' = 𝟙 _) (h : i ≫ q = 𝟙 _)
    (hi : f ≫ i = i' ≫ g) (hq : g ≫ q = q' ≫ f) : IsIso f := by sorry
