-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Cls_rdM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:54.459365+00:00
-- url     : https://prove2.me/submissions/c89f054a-cdbb-46e3-a424-864e063ba3d3

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_BridgeCPX_rep_mul
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG
import Theorems.hex_3b.hex_3b.Thm_Formalism_MainNotions_BridgeCPX_Vsub_deriv
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_BridgeCPX_cj_mul
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_cb.hex_05.Thm_Formalism_MainNotions_BridgeCPX_cj_lie
import Theorems.hex_dc.hex_2c.Thm_Formalism_MainNotions_BridgeCPX_cj_exp
import Theorems.hex_66.hex_01.Thm_Formalism_MainNotions_BridgeCPX_cj_smul
import Theorems.hex_d1.hex_57.Thm_Formalism_MainNotions_BridgeCPX_exists_UJ
import Theorems.hex_fe.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeCPX_UH_mul_exp__8cc4b7973aca
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (w : H) {F : Matrix (Fin n) (Fin n) ℂ → V} (hF : Cls Hm Pc hσ w F) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xᴴ * Hm + Hm * X = 0) : Cls Hm Pc hσ w (rdM X F) := by
  obtain ⟨ι, _, x', x, c, hx', hx, hF⟩ := hF
  choose y hy hder using fun i => Vsub_deriv hσ w (hx i) (cj_lie hP hX)
  refine ⟨ι, inferInstance, x', y, c, hx', hy, fun g hg => ?_⟩
  unfold rdM
  obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)
  have hmem : ∀ t : ℝ, g * NormedSpace.exp ((t : ℂ) • X) ∈ Formalism.QuantumDeterminants.UH Hm := fun t => UH_mul_exp' hP hg hX t
  have e1 : (fun t : ℝ => F (g * NormedSpace.exp ((t : ℂ) • X))) =
      fun t : ℝ => ∑ i, ((innerSL ℂ (x' i)).comp (σ (umat γ))) (σ (NormedSpace.exp ((t : ℂ) • cj Pc X)) (x i)) • c i := by
    funext t
    rw [hF _ (hmem t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [cj_mul hP, cj_exp hP, cj_smul, ← hγ, ← umat_expG (cj_lie hP hX) t]
    have := rep_mul hσ γ (expG ε (cj Pc X) t) (x i)
    show ⟪x' i, σ (umat γ * umat (expG ε (cj Pc X) t)) (x i)⟫_ℂ = _
    have h2 : umat γ * umat (expG ε (cj Pc X) t) = umat (γ * expG ε (cj Pc X) t) := rfl
    rw [h2, this]
    rfl
  rw [e1]
  have hd : HasDerivAt (fun t : ℝ => ∑ i, ((innerSL ℂ (x' i)).comp (σ (umat γ)))
      (σ (NormedSpace.exp ((t : ℂ) • cj Pc X)) (x i)) • c i)
      (∑ i, ((innerSL ℂ (x' i)).comp (σ (umat γ))) (y i) • c i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h3 := ((innerSL ℂ (x' i)).comp (σ (umat γ))).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hder i)
    exact h3.smul_const (c i)
  rw [hd.deriv, ← hγ]
  rfl
end Formalism.MainNotions.BridgeCPX
