-- Prove2me | solution 1 for GlobalTheory.ThKTorus.majW_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:01:07.930142+00:00
-- url     : https://prove2.me/submissions/c737cec3-3aa3-441e-94d1-da03e8492053

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
open GlobalTheory GlobalTheory.ThKTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKTorus
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (A N : ℕ) (t : Fin q → ℝ) (ξ : κ → F)
    (ht : ∀ i, 0 ≤ t i) : 0 ≤ majW blk A N t ξ := by
  unfold majW
  refine mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => ht i) _) (inv_nonneg.2 (mul_nonneg ?_ ?_))
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (ht i) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => (apply_nonneg w _)))) _
  · exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => (apply_nonneg w _))) _
end GlobalTheory.ThKTorus
