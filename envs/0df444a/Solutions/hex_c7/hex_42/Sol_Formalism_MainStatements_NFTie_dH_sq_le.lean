-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.dH_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:27:14.093324+00:00
-- url     : https://prove2.me/submissions/8212eadb-76ff-4749-b4b8-28e57e139c00

import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Theorems.hex_fb.hex_cc.Thm_Formalism_MainStatements_NFTie_det_bigPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP.Gauge
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (p : KB.Pl P Wp Wq) (w : List C.Letter) (a : Wd.Ix (Fin w.length)) (ρ : M.Ty P)
    (c : Fin (P.r + 1) → ℂ) (hG : 0 < TBB.Gp p (TBB.bigPt P.r c)) :
    Top.dH P p.l0 (TBB.TTp p) w (TBB.bigPt P.r c) a ρ ^ 2 ≤
      (∑ ρ' : M.Ty P, |(Top.cW P p.l0 w a ρ').re|) *
        (Complex.normSq ((∏ l : Fin P.r, c l.castSucc) * c (Fin.last P.r)) / TBB.Gp p (TBB.bigPt P.r c)) ^ w.length := by
  have hW : Top.wPt (TBB.TTp p) P.r (TBB.bigPt P.r c) =
      Complex.normSq ((∏ l : Fin P.r, c l.castSucc) * c (Fin.last P.r)) / TBB.Gp p (TBB.bigPt P.r c) := by
    unfold Top.wPt; rw [det_bigPt]; rfl
  unfold Top.dH
  rw [hW, Real.sq_sqrt']
  set W := (Complex.normSq ((∏ l : Fin P.r, c l.castSucc) * c (Fin.last P.r)) / TBB.Gp p (TBB.bigPt P.r c)) ^ w.length
  have hW0 : 0 ≤ W := pow_nonneg (div_nonneg (Complex.normSq_nonneg _) hG.le) _
  have h1 : |(Top.cW P p.l0 w a ρ).re| ≤ ∑ ρ' : M.Ty P, |(Top.cW P p.l0 w a ρ').re| :=
    Finset.single_le_sum (f := fun ρ' => |(Top.cW P p.l0 w a ρ').re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
  have h2 := le_abs_self (Top.cW P p.l0 w a ρ).re
  refine max_le ?_ (mul_nonneg (le_trans (abs_nonneg _) h1) hW0)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_trans h2 h1) hW0
end Formalism.MainStatements.NFTie
