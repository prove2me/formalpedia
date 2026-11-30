-- Prove2me | Theorems.hex_03.hex_20.Thm_P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso___restrict_8dd721a53c6e
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso___restrict_8dd721a53c6e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:28.396411+00:00
-- url     : https://prove2.me/theorems/0320e717-fa08-57d8-b191-dbf1cad5915b
-- title:
--   P2 M Ground Theory Arith Scheme Coh Chow Graph is Iso   restrict 8dd721a53c6e: P2 M Ground Theory Arith Scheme Coh Chow Graph is Iso   restrict 8dd721a53c6e
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Chow Graph is Iso   restrict 8dd721a53c6e construction uses the P2 M Ground Theory Arith Scheme Coh Chow Graph is Iso   restrict 8dd721a53c6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L83-L86

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]

theorem P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso___restrict_8dd721a53c6e : IsIso (π s n U c hc ∣_ W U) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ChowGraph».«isIso_π_restrict» := P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso___restrict_8dd721a53c6e
