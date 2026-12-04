-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.sn_der_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:08:15.849807+00:00
-- url     : https://prove2.me/submissions/9c3ef591-a8c3-48f8-88d9-354048b41a02

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_9d.hex_73.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_succ
import Theorems.hex_5a.hex_5c.Thm_GlobalTheory_TypeSum_SmoothFrechet_der_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (hb : ∀ X : lie (Jm ε), ∑ j, φ j X • b j = X) (k : ℕ) (X : lie (Jm ε)) (v : Fam ε ρ) :
    sn ρ b k (der ρ X v) ≤ sz φ X * sn ρ b (k + 1) v := by
  rw [der_eq hb, sz, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sn_succ]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => sn ρ b k (der ρ (b j) v))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ j)) (abs_nonneg _)
end GlobalTheory.TypeSum.SmoothFrechet
