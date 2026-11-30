-- Prove2me | solution 1 for GlobalTheory.Col.Model.nrm_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:22.195458+00:00
-- url     : https://prove2.me/submissions/67f3be35-81a0-4765-a77d-bca76a9d332d

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
open PowerSeries
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
namespace GlobalTheory.Col.Model
namespace _root_.GlobalTheory.Col.Model
theorem _root_.solution (hu : (p : R) ∈ nonunits R) (h : PowerSeries R) :
    _root_.GlobalTheory.Col.nrm p m hm (_root_.GlobalTheory.Col.ev R p (m + 1) h) = _root_.GlobalTheory.Col.ev R p m (_root_.GlobalTheory.Col.normOp p h) := by
  have hN1 : _root_.GlobalTheory.Col.normOp p h =
      Algebra.norm (PowerSeries R) (_root_.GlobalTheory.Col.Model.toUp p h) := rfl
  have hN2 : _root_.GlobalTheory.Col.nrm p m hm (_root_.GlobalTheory.Col.ev R p (m + 1) h) =
      Algebra.norm (_root_.GlobalTheory.Col.lev R p m)
        (_root_.GlobalTheory.Col.Model.toUpL p m hm (_root_.GlobalTheory.Col.ev R p (m + 1) h)) := rfl
  rw [hN1, hN2, Algebra.norm_eq_matrix_det (_root_.GlobalTheory.Col.Model.basis p hu),
    Algebra.norm_eq_matrix_det (_root_.GlobalTheory.Col.Model.basisL p m hm hu), RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  set c : Fin p → PowerSeries R := fun k =>
    (_root_.GlobalTheory.Col.Model.basis p hu).repr
      (_root_.GlobalTheory.Col.Model.toUp p h * _root_.GlobalTheory.Col.Model.basis p hu j) k with hcdef
  have hb : ∀ k : Fin p, _root_.GlobalTheory.Col.Model.basis p hu k =
      _root_.GlobalTheory.Col.Model.toUp p (X ^ (k : ℕ)) := fun k => by
    unfold _root_.GlobalTheory.Col.Model.basis
    rw [Module.Basis.mk_apply]
    rfl
  have hc : _root_.GlobalTheory.Col.Model.toUp p h * _root_.GlobalTheory.Col.Model.basis p hu j =
      ∑ k, c k • _root_.GlobalTheory.Col.Model.basis p hu k :=
    ((_root_.GlobalTheory.Col.Model.basis p hu).sum_repr _).symm
  have hc' : h * X ^ (j : ℕ) =
      ∑ k, _root_.GlobalTheory.Col.phi p hp.out.pos (c k) * X ^ (k : ℕ) := by
    simp only [Algebra.smul_def, hb] at hc
    exact hc
  have key : _root_.GlobalTheory.Col.Model.toUpL p m hm (_root_.GlobalTheory.Col.ev R p (m + 1) h) *
      _root_.GlobalTheory.Col.Model.basisL p m hm hu j =
      ∑ k, _root_.GlobalTheory.Col.ev R p m (c k) • _root_.GlobalTheory.Col.Model.basisL p m hm hu k := by
    simp only [_root_.GlobalTheory.Col.Model.basisL, Module.Basis.mk_apply, Algebra.smul_def]
    change _root_.GlobalTheory.Col.ev R p (m + 1) h * _root_.GlobalTheory.Col.ev R p (m + 1) (X ^ (j : ℕ)) =
      ∑ k, _root_.GlobalTheory.Col.up p m hm (_root_.GlobalTheory.Col.ev R p m (c k)) *
        _root_.GlobalTheory.Col.ev R p (m + 1) (X ^ (k : ℕ))
    rw [← map_mul, hc', map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, _root_.GlobalTheory.Col.Model.up_ev]
  rw [key, Module.Basis.repr_sum_self]
end _root_.GlobalTheory.Col.Model
end GlobalTheory.Col.Model
