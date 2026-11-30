-- Prove2me | Theorems.hex_07.hex_cf.Thm_GroundTheory_PAdicHodge_le_natDegree_minpoly_of_linearDisjoint
-- name    : GroundTheory.PAdicHodge.le_natDegree_minpoly_of_linearDisjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:02.830549+00:00
-- url     : https://prove2.me/theorems/07cf072c-16f2-4777-881b-945d96fcadf4
-- title:
--   PAdic Hodge: le nat Degree minpoly of linear Disjoint
-- statement:
--   The PAdic Hodge construction uses the le nat Degree minpoly of linear Disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L30-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L30-L108

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial TensorProduct
variable {K₀ C E : Type*} [Field K₀] [Field C] [Field E] [Algebra K₀ C] [Algebra K₀ E]
  (j : C →ₐ[K₀] E) (F : IntermediateField K₀ E) (M N : IntermediateField K₀ C)
  (L : Type*) [Field L] [Algebra K₀ L] [Algebra L C] [IsScalarTower K₀ L C]

theorem GroundTheory.PAdicHodge.le_natDegree_minpoly_of_linearDisjoint (pb : PowerBasis K₀ L)
    (hM : ∀ y : C, j y ∈ F → y ∈ M)
    (hN : ((minpoly K₀ pb.gen).map (algebraMap K₀ N)).Splits)
    (hdisj : (M ⊓ N).LinearDisjoint L) :
    pb.dim ≤ (minpoly F (j (algebraMap L C pb.gen))).natDegree := by sorry
