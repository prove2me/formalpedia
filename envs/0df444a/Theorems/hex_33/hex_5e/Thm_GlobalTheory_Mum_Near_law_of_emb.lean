-- Prove2me | Theorems.hex_33.hex_5e.Thm_GlobalTheory_Mum_Near_law_of_emb
-- name    : GlobalTheory.Mum.Near.law_of_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:20.824768+00:00
-- url     : https://prove2.me/theorems/335e97af-e83a-5737-aec5-252c39df6c0d
-- title:
--   Near: law of emb
-- statement:
--   The Near construction uses the law of emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbedding.lean#L17-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbedding.lean#L17-L64

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidityStatement
import Definitions.hex_39.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenMulPointOnPullbackContainingClosedFibrStatement
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibreStatement
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnionStatement
import Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbedding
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

theorem GlobalTheory.Mum.Near.law_of_emb : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (E : Emb M.π G') (N : Near M.π G') (fU : N.U.left ⟶ PSpace R E.N) (l : pullback N.U.hom M.π ⟶ E.H.toScheme), l ≫ E.H.ι = N.u → l ≫ E.f = pullback.fst _ _ ≫ fU → N.Law := by sorry
