-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.sdd_embM_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T15:14:39.1947+00:00
-- url     : https://prove2.me/submissions/98c3f760-108b-487c-908b-2390a8029fc8

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_4d.hex_75.Def_ReciprocityTheory_SemistableReduction_SemiDegDA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {K : Type} [Field K] [NumberField K] {r k : ℕ} (σ : K →+* ℂ)
    (b : Fin k → Fin r → K) (hb : LinearIndependent K b) : Function.Injective (embM σ b).mulVec := by
  classical
  let M : Matrix (Fin r) (Fin k) K := Matrix.of fun l i => b i l
  have hM : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hs : ∑ i, x i • b i = M.mulVecLin x := by
      ext l
      simp [M, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [hx] at hs
    exact funext (Fintype.linearIndependent_iff.mp hb x hs)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin (LinearMap.ker_eq_bot.mpr hM)
  have hLM : LinearMap.toMatrix' g * M = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hg x
  have hE : embM σ b = M.map σ := rfl
  intro x y hxy
  have e := congrArg ((LinearMap.toMatrix' g).map σ).mulVec hxy
  simp only [hE, Matrix.mulVec_mulVec, ← Matrix.map_mul, hLM, Matrix.map_one _ (map_zero σ) (map_one σ),
    Matrix.one_mulVec] at e
  exact e
end ReciprocityTheory.MultiplicativeHeights
