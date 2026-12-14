-- Prove2me | solution 1 for ChainMapHierarchy.theorem_B_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:44:23.492806+00:00
-- url     : https://prove2.me/submissions/8e179491-631b-4b8f-a434-d2d6d994bccb

import Mathlib
import Definitions.hex_89.hex_c2.Def_ChainMapHierarchy_RingComplexes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_e5a47de9

open ChainMapHierarchy

lemma sgnZ_add {R : Type} [CommRing R] (a b : ℤ) :
    sgnZ R (a + b) = sgnZ R a * sgnZ R b := by
  unfold sgnZ
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Int.even_add]

/-- The reindexing `(y, (x, ())) ↦ (x, y)`. -/
def reidx {R : Type} [CommRing R] (C D : BasedComplex R) :
    (tensorR D (dualR C)).ι ≃ (ihomR C D).ι where
  toFun p := (p.2.1, p.1)
  invFun q := (q.2, (q.1, ()))
  left_inv p := by rcases p with ⟨y, x, u⟩; rfl
  right_inv q := by rcases q with ⟨x, y⟩; rfl

lemma deg_reidx {R : Type} [CommRing R] (C D : BasedComplex R) (p : (tensorR D (dualR C)).ι) :
    (ihomR C D).deg (reidx C D p) = (tensorR D (dualR C)).deg p := by
  rcases p with ⟨y, x, u⟩
  show D.deg y - C.deg x = D.deg y + (0 - C.deg x)
  ring

lemma ihomR_bd_apply {R : Type} [CommRing R] (X Y : BasedComplex R) (q p : (ihomR X Y).ι) :
    (ihomR X Y).bd q p = (if q.1 = p.1 then Y.bd q.2 p.2 else 0) -
      sgnZ R (Y.deg p.2 - X.deg p.1) * (if q.2 = p.2 then X.bd p.1 q.1 else 0) := by
  simp only [ihomR, homBdR, elemMap, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  congr 1
  · rw [Finset.sum_eq_single p.2]
    · by_cases h : q.1 = p.1 <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  · congr 1
    rw [Finset.sum_eq_single p.1]
    · by_cases h : q.2 = p.2 <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp

lemma unitR_bd {R : Type} [CommRing R] (a b : (unitR R).ι) : (unitR R).bd a b = 0 := rfl

lemma unitR_deg {R : Type} [CommRing R] (a : (unitR R).ι) : (unitR R).deg a = 0 := rfl

lemma bd_reidx {R : Type} [CommRing R] (C D : BasedComplex R) :
    (tensorR D (dualR C)).bd = (ihomR C D).bd.submatrix (reidx C D) (reidx C D) := by
  funext q p
  rcases q with ⟨y, x, u⟩
  rcases p with ⟨y₀, x₀, u₀⟩
  have hu : u = u₀ := Subsingleton.elim (α := Unit) u u₀
  subst hu
  have h1 := ihomR_bd_apply C (unitR R) ((x, u) : (ihomR C (unitR R)).ι)
    ((x₀, u) : (ihomR C (unitR R)).ι)
  have h2 := ihomR_bd_apply C D ((x, y) : (ihomR C D).ι) ((x₀, y₀) : (ihomR C D).ι)
  change (if ((x, u) : (ihomR C (unitR R)).ι) = (x₀, u) then D.bd y y₀ else 0) +
      sgnZ R (D.deg y₀) * (if y = y₀ then (ihomR C (unitR R)).bd (x, u) (x₀, u) else 0) =
    (ihomR C D).bd (x, y) (x₀, y₀)
  rw [h1, h2]
  dsimp only
  rw [unitR_bd, unitR_deg]
  have hs : sgnZ R (D.deg y₀ - C.deg x₀) = sgnZ R (D.deg y₀) * sgnZ R (0 - C.deg x₀) := by
    rw [← sgnZ_add]; congr 1; ring
  rw [hs]
  by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [hx, hy] <;> ring

end P2M_e5a47de9

open P2M_e5a47de9 in
theorem solution {R : Type} [CommRing R] (C D : BasedComplex R) (hC : C.IsChainComplex)
    (hD : D.IsChainComplex) :
    Nonempty (ChainIso (ihomR C D) (tensorR D (dualR C))) := by
  refine ⟨{ toEquiv := LinearEquiv.funCongrLeft R R (reidx C D), map_deg := ?_, comm_bd := ?_ }⟩
  · intro j v
    constructor
    · intro hv p hp
      exact hv _ (by rw [deg_reidx]; exact hp)
    · intro hv q hq
      have := hv ((reidx C D).symm q) (by rw [← deg_reidx]; simpa using hq)
      simpa [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] using this
  · intro v
    funext p
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, bdMap,
      Matrix.mulVecLin_apply]
    rw [bd_reidx, submatrix_mulVec_equiv]
    congr 2
