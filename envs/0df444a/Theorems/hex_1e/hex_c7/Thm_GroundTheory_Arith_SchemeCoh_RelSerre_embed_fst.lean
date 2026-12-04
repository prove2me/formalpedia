-- Prove2me | Theorems.hex_1e.hex_c7.Thm_GroundTheory_Arith_SchemeCoh_RelSerre_embed_fst
-- name    : GroundTheory.Arith.SchemeCoh.RelSerre.embed_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:43.91083+00:00
-- url     : https://prove2.me/theorems/1ec7d035-31e9-57a7-bbc5-17f5a6b58dd5
-- title:
--   Rel Serre: embed fst
-- statement:
--   The Rel Serre construction uses the embed fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelSerreLocal.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/RelSerreLocal.lean#L128-L137

import Definitions.hex_b2.hex_1f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreLocal
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.RelSerre
variable {A : Type u} [CommRing A] {X X' : Scheme.{u}} [X.Over (Spec (.of A))] {N : ℕ}
variable (i : X' ⟶ projectiveSpace A N) (ψ : X' ⟶ X)
  (h : i ≫ ProjSpace.toSpecBase A N = ψ ≫ (X ↘ Spec (.of A)))

theorem GroundTheory.Arith.SchemeCoh.RelSerre.embed_fst {V : X.Opens} (hV : IsAffineOpen V) :
    letI := baseAlgebra A hV
    embed i ψ h hV ≫ pullback.fst _ _ = (ψ ⁻¹ᵁ V).ι ≫ i := by sorry
