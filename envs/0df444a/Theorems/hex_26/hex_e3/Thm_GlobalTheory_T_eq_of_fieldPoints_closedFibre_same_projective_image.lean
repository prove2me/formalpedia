-- Prove2me | Theorems.hex_26.hex_e3.Thm_GlobalTheory_T_eq_of_fieldPoints_closedFibre_same_projective_image
-- name    : GlobalTheory.T.eq_of_fieldPoints_closedFibre_same_projective_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:59:47.713861+00:00
-- url     : https://prove2.me/theorems/26e30154-95a2-5b26-8a0a-470767459c00
-- title:
--   T: eq of field Points closed Fibre same projective image
-- statement:
--   The T construction uses the eq of field Points closed Fibre same projective image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfFieldPointsClosedFibreSameProjectiveImageStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfFieldPointsClosedFibreSameProjectiveImageStatement.lean#L11-L12

import Mathlib
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFieldPointsClosedFibreSameProjectiveImage
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_7d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFieldPointsClosedFibreSameProjectiveImageStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_of_fieldPoints_closedFibre_same_projective_image : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (M : Modif R) (G' : Over M.S) [GrpObj G'] (E : Emb M.π G') (Ω : Type) [Field Ω] (p p' : Sp Ω ⟶ E.H.toScheme), (∀ t, M.π (G'.hom (E.H.ι (p t))) = closedPoint R) → p ≫ E.H.ι ≫ G'.hom = p' ≫ E.H.ι ≫ G'.hom → p ≫ E.f = p' ≫ E.f → p = p' := by sorry
