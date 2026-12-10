-- Prove2me | Theorems.hex_19.hex_ac.Thm_GlobalTheory_RayEv_Ray_surjective_quasiCompact_q
-- name    : GlobalTheory.RayEv.Ray.surjective_quasiCompact_q
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:13:16.733281+00:00
-- url     : https://prove2.me/theorems/19acafaf-3515-5b9f-bc4a-2b502320aa1d
-- title:
--   Ray: surjective quasi Compact q
-- statement:
--   The Ray construction uses the surjective quasi Compact q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveQuasiCompactQ.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveQuasiCompactQ.lean#L17-L55

import Mathlib
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveQuasiCompactQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]

theorem GlobalTheory.RayEv.Ray.surjective_quasiCompact_q {oa : D.OAct O} (Y : Ray oa) :
    Surjective Y.q.left ∧ QuasiCompact Y.q.left := by sorry
