-- Prove2me | Theorems.hex_33.hex_fb.Thm_GlobalTheory_ZH_PerpKerRank_perp_ker_equiv
-- name    : GlobalTheory.ZH.PerpKerRank.perp_ker_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:44:53.606733+00:00
-- url     : https://prove2.me/theorems/33fbaf1c-6613-56f3-9a8e-16c9dc64e587
-- title:
--   Perp Ker Rank: perp ker equiv
-- statement:
--   The Perp Ker Rank construction uses the perp ker equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPerpKerEquivHom.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPerpKerEquivHom.lean#L49-L53

import Mathlib
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPerpKerEquivHom
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PerpKerRank

theorem GlobalTheory.ZH.PerpKerRank.perp_ker_equiv : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (yy : S.Gam →+ X ⧸ (nsmulAddMonoidHom (S.r * S.N) : X →+ X).range), Function.Surjective yy → S.IsoFree (S.perp yy.ker) → Nonempty (S.perp yy.ker ≃+ (Fin (Module.finrank ℤ X) → ZMod (S.r * S.N))) := by sorry
