-- Prove2me | solution 1 for HsVirial.hardSphereTreeParent_index_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:25.319168+00:00
-- url     : https://prove2.me/submissions/b5c83a41-5730-4481-abd5-6089d5156939

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Theorems.hex_89.hex_8a.Thm_HsVirial_hardSphereTreeParent_dist_succ
import Theorems.hex_35.hex_53.Thm_HsVirial_hardSphereFreeParticleIndex_freeIndex

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1))
    (hp : hardSphereTreeParent hT i ≠ 0) :
    @LT.lt (Fin (k - 1)) (hardSphereTreeIndexOrder T hT).toLT
      (hardSphereFreeIndex (hardSphereTreeParent hT i) hp) i := by
  change toLex ((hardSphereTreeGraph T).dist 0
      (hardSphereFreeParticleIndex (hardSphereFreeIndex
        (hardSphereTreeParent hT i) hp)),
      hardSphereFreeParticleIndex (hardSphereFreeIndex
        (hardSphereTreeParent hT i) hp)) <
      toLex ((hardSphereTreeGraph T).dist 0 (hardSphereFreeParticleIndex i),
        hardSphereFreeParticleIndex i)
  rw [hardSphereFreeParticleIndex_freeIndex]
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl (by
    have h := hardSphereTreeParent_dist_succ hT i
    omega)
end HsVirial
