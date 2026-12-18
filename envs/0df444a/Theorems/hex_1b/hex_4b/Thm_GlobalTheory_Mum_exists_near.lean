-- Prove2me | Theorems.hex_1b.hex_4b.Thm_GlobalTheory_Mum_exists_near
-- name    : GlobalTheory.Mum.exists_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:19.895004+00:00
-- url     : https://prove2.me/theorems/1b4b17c8-8d72-5a03-ac31-dcf67b394208
-- title:
--   Mum: exists near
-- statement:
--   The Mum construction uses the exists near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothModelNearClosedFibreEmbedding.lean#L19-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothModelNearClosedFibreEmbedding.lean#L19-L88

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_a5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProperStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChartProductAtClosedPointClosedFibreStatement
import Definitions.hex_4b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackRestrictISupOfForallRestrictStatement
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothISupOpensCompOfForallSmoothStatement
import Definitions.hex_7d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFieldPointsClosedFibreSameProjectiveImageStatement
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedPointsClosedFibreMemStatement
import Definitions.hex_ee.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothModelNearClosedFibreEmbedding
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_near : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ E : Emb M.π G', ∃ (N : Near M.π G') (fU : N.U.left ⟶ PSpace R E.N) (l : pullback N.U.hom M.π ⟶ E.H.toScheme), l ≫ E.H.ι = N.u ∧ l ≫ E.f = pullback.fst _ _ ≫ fU := by sorry
