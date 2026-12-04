-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.formLev_sesq_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:53.536445+00:00
-- url     : https://prove2.me/submissions/993c1013-facd-49a3-8b45-2d4ce123b893

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_34.hex_4d.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_inCC
import Theorems.hex_62.hex_cc.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_hS
import Theorems.hex_72.hex_b6.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_actOp_eq
import Theorems.hex_b2.hex_00.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_thr_AB
import Theorems.hex_d7.hex_32.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_thr_mm
import Theorems.hex_e4.hex_50.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_beta_congr
import Theorems.hex_20.hex_93.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_beta_sesq
import Theorems.hex_8d.hex_8a.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_mono
import Theorems.hex_60.hex_5f.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P0 : M.Par)
    (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter) (A : ℝ) (mm : ℕ)
    (hA : P5.Auser P0 w.length + 1 ≤ A) (hmm : P5.mmUser P0 w.length ≤ mm)
    (x x' y : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (c : ℂ)
    (hx : ∀ a, InCC A mm (x a)) (hx' : ∀ a, InCC A mm (x' a)) (hy : ∀ a, InCC A mm (y a)) :
    D.formLev T s j w (x + c • x') y = D.formLev T s j w x y + c * D.formLev T s j w x' y ∧
      D.formLev T s j w y (x + c • x') = D.formLev T s j w y x + starRingEnd ℂ c * D.formLev T s j w y x' := by
  have hS := ma_hS P0 T s j w

  have hAB : AB P0.k (P0.r - ↑j) ≤ A - 2 * (w.length : ℝ) := by
    have h1 := pd_thr_AB P0 j w.length A hA
    linarith
  have hm5 : 5 + (2 * (P0.r - ↑j) + P0.k + 1) * w.length ≤ mm := pd_thr_mm P0 j w.length mm hmm
  have hN0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _

  have hin : ∀ {F : B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)}, InCC A mm F →
      InCC (A - 2 * (w.length : ℝ) + ((2 * w.length : ℕ) : ℝ)) (5 + (2 * (P0.r - ↑j) + P0.k + 1) * w.length) F :=
    fun h => sq_inCC_mono (by push_cast; linarith) hm5 h

  have hvec : ∀ v : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp),
      (∀ a, InCC A mm (v a)) → ∀ a,
        InCC (A - 2 * (w.length : ℝ)) 5 (D.actOp (D.RRlev T s j w) v a) := by
    intro v hv a
    rw [ma_actOp_eq]
    exact sq_inCC_sum Finset.univ (fun b => (D.RRlev T s j w a b) (v b)) (fun b _ => ma_inCC (hS a b) (hin (hv b)))
  have hlow : ∀ {F : B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)}, InCC A mm F →
      InCC (A - 2 * (w.length : ℝ)) 5 F := fun h =>
    sq_inCC_mono (by linarith) (by omega) h
  refine ⟨?_, ?_⟩
  · show ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) (x + c • x') a) (y a) =
      ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) x a) (y a) +
        c * ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) x' a) (y a)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hGV : ∀ g ∈ GV P0.k (P0.r - j), D.actOp (D.RRlev T s j w) (x + c • x') a g =
        (D.actOp (D.RRlev T s j w) x a + c • D.actOp (D.RRlev T s j w) x' a) g := by
      intro g hg
      show (∑ b, D.ap (D.RRlev T s j w a b) ((x + c • x') b)) g =
        (∑ b, D.ap (D.RRlev T s j w a b) (x b) + c • ∑ b, D.ap (D.RRlev T s j w a b) (x' b)) g
      rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (hS a b).2.1 _ _ (x b) (x' b) c (hin (hx b)) (hin (hx' b)) g hg
    rw [sq_beta_congr (T.bs j) hGV]
    exact (sq_beta_sesq (T.bs j) hAB (hvec x hx a) (hvec x' hx' a) (hlow (hy a)) c).1
  · show ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) y a) ((x + c • x') a) =
      ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) y a) (x a) +
        conj c * ∑ a, beta (T.bs j) (D.actOp (D.RRlev T s j w) y a) (x' a)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (sq_beta_sesq (T.bs j) hAB (hlow (hx a)) (hlow (hx' a)) (hvec y hy a) c).2
end Formalism.FourierDecayAlt.P.JCx4
