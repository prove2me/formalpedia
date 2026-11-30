-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.exists_conj_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:56:56.417705+00:00
-- url     : https://prove2.me/submissions/5c04fa31-9414-4c45-8c5a-6788cdf4f1a8

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution {ϖ : O} {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) (y : Matrix (Fin n) (Fin n) O)
    (γ : GL (Ix n) O) (hγ : γ ∈ Gam2 (n := n) ϖ) :
    ∃ B : Matrix (Ix n) (Ix n) O, (algebraMap O L).mapMatrix B =
      (((nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)))⁻¹ * inL γ *
        nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) : GL (Ix n) L)).1 := by
  classical
  have hent : ∀ i j, ∃ a : O, a * ϖ ^ 2 = γ.1 i j - (1 : Matrix (Ix n) (Ix n) O) i j := by
    intro i j
    have h1 : (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2})) γ) = 1 := hγ
    have h2 := congrArg (fun u : GL (Ix n) (O ⧸ Ideal.span {ϖ ^ 2}) => u.1 i j) h1
    have h3 : Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) (γ.1 i j) =
        Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) ((1 : Matrix (Ix n) (Ix n) O) i j) := by
      simpa [Matrix.GeneralLinearGroup.map, Matrix.one_apply, apply_ite (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}))] using h2
    exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h3)
  choose A hA using hent
  let A' : Matrix (Ix n) (Ix n) O := Matrix.of A
  have hγ' : γ.1 = 1 + (ϖ ^ 2) • A' := by
    ext i j
    simp [A', hA, mul_comm]
  let f := (algebraMap O L).mapMatrix (m := Ix n)
  set x := (w⁻¹ : Lˣ).1 • y.map (algebraMap O L) with hx
  let Ep : Matrix (Ix n) (Ix n) O := fromBlocks (ϖ • 1) y 0 (ϖ • 1)
  let Em : Matrix (Ix n) (Ix n) O := fromBlocks (ϖ • 1) (-y) 0 (ϖ • 1)
  have hwx : (w : L) • x = y.map (algebraMap O L) := by
    simp [hx, smul_smul]
  have hs : ∀ c : O, (c • (1 : Matrix (Fin n) (Fin n) O)).map (algebraMap O L) =
      (algebraMap O L c) • (1 : Matrix (Fin n) (Fin n) L) := by
    intro c
    ext i j
    simp [Matrix.one_apply, apply_ite (algebraMap O L)]
  have hEp : f Ep = (w : L) • (nU x).1 := by
    rw [show (nU x).1 = fromBlocks 1 x 0 1 from rfl, Matrix.fromBlocks_smul, hwx, hw]
    simp only [f, Ep, RingHom.mapMatrix_apply, Matrix.fromBlocks_map, hs]
    simp
  have hEm : f Em = (w : L) • ((nU x)⁻¹).1 := by
    rw [show ((nU x)⁻¹).1 = fromBlocks 1 (-x) 0 1 from rfl, Matrix.fromBlocks_smul, smul_neg, hwx, hw]
    have hneg : (-y).map (algebraMap O L) = -(y.map (algebraMap O L)) := by
      ext i j
      simp
    simp only [f, Em, RingHom.mapMatrix_apply, Matrix.fromBlocks_map, hs, hneg]
    simp
  have hγL : (inL γ : GL (Ix n) L).1 = 1 + (algebraMap O L ϖ) ^ 2 • f A' := by
    have : (inL γ : GL (Ix n) L).1 = f γ.1 := rfl
    rw [this, hγ', map_add, map_one]
    congr 1
    ext i j
    simp [f]
  have hXX : ((nU x)⁻¹).1 * (nU x).1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]
    rfl
  refine ⟨1 + Em * A' * Ep, ?_⟩
  rw [Units.val_mul, Units.val_mul, hγL, map_add, map_one, map_mul, map_mul, hEp, hEm,
    mul_add, add_mul, mul_one, hXX, ← hw]
  congr 1
  simp [f, smul_smul, pow_two, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.Jp.AltPf
