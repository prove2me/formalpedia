-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.blockPoly_corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:40.780982+00:00
-- url     : https://prove2.me/submissions/5207229e-66f3-4b94-a643-6af532f0b8e6

import Definitions.hex_67.hex_12.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_IdemFactor
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {K : Type} [Field K] {d S : Type} [Fintype d] [DecidableEq d] [Fintype S]
    [DecidableEq S] (e : Matrix d d K) (U : Matrix d S K) (W : Matrix S d K) (hUW : U * W = e)
    (hWU : W * U = 1) (A : Matrix S S K) : blockPoly e (U * A * W) = A.charpoly := by
  unfold blockPoly Matrix.charpoly Matrix.charmatrix
  let C' : K →+* Polynomial K := Polynomial.C
  have hUW' : U.map C' * W.map C' = e.map C' := by rw [← Matrix.map_mul, hUW]
  have hWU' : W.map C' * U.map C' = 1 := by
    rw [← Matrix.map_mul, hWU, Matrix.map_one _ C'.map_zero C'.map_one]
  have hx' : (U * A * W).map C' = U.map C' * A.map C' * W.map C' := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  have h1 : (Polynomial.X : Polynomial K) • e.map C' - (U * A * W).map C' + (1 - e).map C' =
      1 + U.map C' * (((Polynomial.X : Polynomial K) • 1 - A.map C' - 1) * W.map C') := by
    have h2 : (1 - e).map C' = 1 - e.map C' := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h2, hx', ← hUW']
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_assoc]
    abel
  rw [h1, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, hWU', Matrix.mul_one]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, C']
end Formalism.RepresentationBoundsCohomology.ringDataObjects
