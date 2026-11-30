-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_weighted_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:23:45.845194+00:00
-- url     : https://prove2.me/submissions/2db815a2-c5af-453c-9e03-e79791fe04b7

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_cf.hex_76.Thm_Formalism_MainNotions_G_symbolGeneratorData_symbol_weight_factor
import Theorems.hex_9a.hex_88.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_aeval
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)
variable (O : Type) [CommRing O]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hn : Even n') (Y : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) (o : ℕ)
    (hY : IsWeightedHomogeneous (symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p)) Y o) :
    IsWeightedHomogeneous (normalVariableWeight n' (r + K) r) (phSeg O K p F j (plnm F j O K Y)) o := by
  rw [segment_substitution_aeval]
  have h : aeval (fun v => (X (rho F j (r + K) v) : RRing O n' (r + K)) ^ omL F j p v.1) Y =
      ∑ m ∈ Y.support,
        aeval (fun v => (X (rho F j (r + K) v) : RRing O n' (r + K)) ^ omL F j p v.1) (monomial m (coeff m Y)) := by
    conv_lhs => rw [Y.as_sum]
    rw [map_sum]
  rw [h]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  rw [aeval_monomial]
  have hw : Finsupp.weight (symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p)) m = o :=
    hY (mem_support_iff.1 hm)
  have hC : algebraMap O (RRing O n' (r + K)) (coeff m Y) = C (coeff m Y) := rfl
  rw [hC]
  apply IsWeightedHomogeneous.C_mul
  rw [← hw, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  have h1 := ((isWeightedHomogeneous_X O (normalVariableWeight n' (r + K) r) (rho F j (r + K) v)).pow (omL F j p v.1)).pow (m v)
  have e : m v • symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p) v =
      m v • (omL F j p v.1 • normalVariableWeight n' (r + K) r (rho F j (r + K) v)) := by
    rw [symbol_weight_factor F j p K hn v]; rfl
  rw [e]
  exact h1
end Formalism.MainNotions.G.symbolGeneratorData
