-- Prove2me | Theorems.hex_32.hex_d4.Thm_GlobalTheory_PureLift_IsPure_mem_Fil
-- name    : GlobalTheory.PureLift.IsPure.mem_Fil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:47:11.052445+00:00
-- url     : https://prove2.me/theorems/32d48205-7cdc-56d4-b445-9fd0389c1a77
-- title:
--   Is Pure: mem Fil
-- statement:
--   The Is Pure construction uses the mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPureBCId.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPureBCId.lean#L23-L29

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PureLift

theorem GlobalTheory.PureLift.IsPure.mem_Fil {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {W : A ⟶ A} [IsMonHom W] {r r' s : R}
    (h : IsPure A W r' s) (hu : IsUnit (r - s)) {y : HdR A} (hy : push (dp0 R) (𝟙 _) W y = r • y) : y ∈ Fil A := by sorry
