-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.qR_crdEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:56.771803+00:00
-- url     : https://prove2.me/submissions/f13af0cf-6f5b-4144-a37c-2c94a8e84d39

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_2f.hex_93.Thm_ReciprocityTheory_GeometryOfNumbersTheory_form_eq_qC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
private lemma qR_map_re_eq_qC_ofReal {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (y : Fin r → ℝ) :
    qR (G.map Complex.re) y = qC G (fun i => (y i : ℂ)) := by
  unfold qR qC
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.re_ofReal_mul, Complex.re_mul_ofReal, Matrix.map_apply] <;> ring
end ReciprocityTheory.GeometryOfNumbersTheory
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
end ReciprocityTheory.GeometryOfNumbersTheory
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v))
    (w : {w : InfinitePlace K // w.IsReal}) :
    qR (gramR h v w) (fun i => (crdEmb hli x i).1 w) = (h.form w.1.embedding x x).re := by
  rw [form_eq_qC h w.1.embedding hli hx, gramR, qR_map_re_eq_qC_ofReal]
  congr 1
  funext i
  show ((InfinitePlace.embedding_of_isReal w.2 (crd hli x i) : ℝ) : ℂ) = _
  exact InfinitePlace.embedding_of_isReal_apply w.2 _
end ReciprocityTheory.GeometryOfNumbersTheory
