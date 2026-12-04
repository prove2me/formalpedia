-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.step_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:54:01.819235+00:00
-- url     : https://prove2.me/submissions/f516b603-1102-4030-bee4-210f90d74e5b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_75.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_comm_mul
import Theorems.hex_41.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ts_comm
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_Ts_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Matrix
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (σ : Site A) (s : List (Site A)) (QQ : ℂ → M2 A) (h : SitesOK QQ (σ :: s)) :
    SitesOK (fun Y => (Ts σ (star Y))ᴴ * QQ Y * Ts σ Y) s := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h2
  refine ⟨fun τ hτ => ⟨(h1 τ (List.mem_cons_of_mem _ hτ)).1, ?_⟩, h2.2⟩
  intro Y i j x hx
  have hc := h2.1 τ hτ
  have hT : ∀ y ∈ ops τ, ∀ (Z : ℂ) a b, Commute (Ts σ Z a b) y := fun y hy Z a b =>
    (Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.Ts_comm σ y (hc _ (Or.inl (by simp [hol])) y hy).symm
      (hc _ (Or.inl (by simp [hol])) y hy).symm (hc _ (Or.inl (by simp [hol])) y hy).symm Z a b).symm
  have hsx : star x ∈ ops τ := by
    rcases hx with hx | hx
    · right; rwa [star_star]
    · left; exact hx
  refine comm_mul x _ _ (comm_mul x _ _ (fun a b => ?_) fun a b => (h1 τ (List.mem_cons_of_mem _ hτ)).2 Y a b x hx)
    (hT x hx Y) i j
  rw [Matrix.conjTranspose_apply]
  have := (hT _ hsx (star Y) b a).star_star
  rwa [star_star] at this
end Formalism.FourierDecayAlt.P.MAx2.R2
