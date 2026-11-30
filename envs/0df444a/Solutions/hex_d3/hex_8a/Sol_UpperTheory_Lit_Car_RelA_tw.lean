-- Prove2me | solution 1 for UpperTheory.Lit.Car.RelA.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:41.699779+00:00
-- url     : https://prove2.me/submissions/e69eca90-8c2f-4731-ae6f-54c62452e734

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.Lit.Car
namespace RelA
theorem _root_.solution {w : PlE H} {x y : A.LP w} (h : RelA N A x y) (s : ℝ) : RelA N A (A.lpTw x s) (A.lpTw y s) := by
  refine ⟨by rw [A.lpDim_tw, A.lpDim_tw, h.dim], by rw [A.monomial_twist_iff, A.monomial_twist_iff]; exact h.mono, fun hy σ hσ => ?_⟩
  rw [A.inePol_tw _ _ σ hσ, A.inePol_tw _ _ σ hσ]
  refine h.ine (fun τ hτ => ?_) σ hσ
  have := hy τ hτ
  rwa [A.inePol_tw _ _ τ (comm_le_ine w hτ), A.lpDim_tw] at this
end RelA
end UpperTheory.Lit.Car
