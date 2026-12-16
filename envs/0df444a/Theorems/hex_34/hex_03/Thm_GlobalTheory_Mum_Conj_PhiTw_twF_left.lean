-- Prove2me | Theorems.hex_34.hex_03.Thm_GlobalTheory_Mum_Conj_PhiTw_twF_left
-- name    : GlobalTheory.Mum.Conj.PhiTw.twF_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:32:28.696099+00:00
-- url     : https://prove2.me/theorems/3403da59-161a-570a-84a7-a0aca797c1ea
-- title:
--   Phi Tw: tw F left
-- statement:
--   The Phi Tw construction uses the tw F left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OperatorRelationPullbackGaloisAutomorphism.lean#L49-L49

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.Mum.Conj.PhiTw.twF_left (ρ : Kb R →ₐ[FractionRing R] Kb R) : (twF ρ).left = spMap ρ.toRingHom := by sorry
