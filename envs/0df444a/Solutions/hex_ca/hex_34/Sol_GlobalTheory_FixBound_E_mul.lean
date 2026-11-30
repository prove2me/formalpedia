-- Prove2me | solution 1 for GlobalTheory.FixBound.E_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:03.108152+00:00
-- url     : https://prove2.me/submissions/7c824da6-b931-4fe8-ba8a-38173aacf9fc

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_58.hex_48.Thm_GlobalTheory_FixBound_enorm_nonneg
import Theorems.hex_b3.hex_df.Thm_GlobalTheory_FixBound_enorm_mul_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution (G : HTGroup p) (g h : Gr G 1) : E G (g * h) ≤ E G g * E G h := by
  unfold E
  set a := enorm ((g.1 : Matrix (Fin 1) (Fin 1) (Qr p 1)).map (algebraMap (Qr p 1) (PadicAlgCl p)))
  set a' := enorm ((h.1 : Matrix (Fin 1) (Fin 1) (Qr p 1)).map (algebraMap (Qr p 1) (PadicAlgCl p)))
  set b := fun w => enorm ((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w)))
  set b' := fun w => enorm ((h.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w)))
  have h1 : enorm (((g * h).1 : Matrix (Fin 1) (Fin 1) (Qr p 1)).map (algebraMap (Qr p 1) (PadicAlgCl p))) ≤ a * a' := by
    rw [Prod.fst_mul, Units.val_mul, Matrix.map_mul]; exact enorm_mul_le _ _
  have h2 : ∀ w, enorm (((g * h).2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w))) ≤
      b w * b' w := by
    intro w
    rw [Prod.snd_mul, Pi.mul_apply, Units.val_mul, Matrix.map_mul]; exact enorm_mul_le _ _
  have ha : 0 ≤ a := enorm_nonneg _
  have ha' : 0 ≤ a' := enorm_nonneg _
  have hb : ∀ w, 0 ≤ b w := fun _ => enorm_nonneg _
  have hb' : ∀ w, 0 ≤ b' w := fun _ => enorm_nonneg _
  have hB : 0 ≤ ∑ w, b w := Finset.sum_nonneg fun w _ => hb w
  have hB' : 0 ≤ ∑ w, b' w := Finset.sum_nonneg fun w _ => hb' w
  have h3 : ∑ w, b w * b' w ≤ (∑ w, b w) * ∑ w, b' w := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := b') (fun w _ => hb' w) (Finset.mem_univ w)) (hb w)
  have h4 : ∑ w, enorm (((g * h).2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w))) ≤
      ∑ w, b w * b' w := Finset.sum_le_sum fun w _ => h2 w
  nlinarith [mul_nonneg ha hB', mul_nonneg hB ha']
end GlobalTheory.FixBound
