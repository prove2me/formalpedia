-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:58.34213+00:00
-- url     : https://prove2.me/submissions/ae21a3f1-be32-46be-9b77-5598242ca59d

import Definitions.hex_1a.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_InclInj
import Definitions.hex_72.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_EvCob
import Theorems.hex_28.hex_4e.Thm_PositivityTheory_KB_SplitAffineSpectral_EvaluationCoboundary_ev_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral
open PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary
open PositivityTheory.KB
namespace PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary
theorem _root_.solution {G : Type} [Group G] (j : ℕ) (e : (Fin (j + 1) → G) → ℝ) (he : Inv (MonoidHom.id G) e)
    (g : Fin (j + 1) → G) :
    dC e (fun i => (MonoidHom.id G) (Fin.partialProd g i) • (1 : G)) =
      ev (MonoidHom.id G) e 1 (bd G j (Finsupp.single g 1)) := by
  rw [ev_eq, bd, Finsupp.linearCombination_single, one_smul, map_add, map_sum,
    Finsupp.linearCombination_single, dC, Fin.sum_univ_succ]
  simp only [MonoidHom.id_apply, smul_eq_mul, mul_one, Fin.succAbove_zero, one_smul,
    Fin.val_zero, pow_zero, one_mul, map_smul, Finsupp.linearCombination_single, Fin.val_succ]
  congr 1
  · have h := he (g 0) fun i => Fin.partialProd (fun i => g i.succ) i
    simp only [MonoidHom.id_apply, smul_eq_mul] at h
    rw [← h]
    congr 1
    funext i
    rw [Fin.partialProd_succ']
    rfl
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.partialProd_contractNth]
    rfl
end PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary
