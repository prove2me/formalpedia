-- Prove2me | solution 1 for GlobalTheory.DefSkewStab.exists_open_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:22:58.207528+00:00
-- url     : https://prove2.me/submissions/5f47ce2e-d2a9-423c-bb6f-1374a55fea5e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_a4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupersetStab
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Theorems.hex_40.hex_01.Thm_GlobalTheory_DefSkewStab_isOpen_stab_of_theta_one
import Theorems.hex_45.hex_35.Thm_GlobalTheory_DefSkewStab_blkMat_mulVec_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fb.hex_e8.Thm_GlobalTheory_DefiniteCartan_eq_one_of_hasSig
import Theorems.hex_7b.hex_9a.Thm_GlobalTheory_LatHatClosed_isClosed_latHat
import Theorems.hex_0c.hex_a4.Thm_GlobalTheory_StabBoundedSkew_exists_compact_superset_stab
import Theorems.hex_be.hex_bf.Thm_GlobalTheory_StabHaar_isClosed_stabK
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory GlobalTheory.DefSkewStab
open GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DefSkewStab
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ)
    (W : Spc F E n), B.IsGood σ → W.IsSkew σ B n 0 →
    ∀ W₂ : Spc F E (n + n), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ K₂ : Subgroup (UA σ W₂.J), IsStab B K₂ →
    ∃ K : Subgroup (UA σ W.J), IsOpen (K : Set (UA σ W.J)) ∧ IsCompact (K : Set (UA σ W.J)) ∧ ∀ k ∈ K, i (k, 1) ∈ K₂ := by
  intro _ F E _ _ _ _ _ σ B n W hB hW W₂ _ hL hθ₂ i hi K₂ hK₂
  have hθ : ∀ w, W.θ w = 1 := fun w => GlobalTheory.DefiniteCartan.eq_one_of_hasSig (hW.sig w) (hW.cartan w)
  have hK := GlobalTheory.StabHaar.isStab_stabK (σ := σ) B W
  refine ⟨GlobalTheory.StabHaar.stabK B W, isOpen_stab_of_theta_one hW.lat hθ hK, ?_, fun k hk => ?_⟩
  · obtain ⟨C, hC, hsub⟩ := GlobalTheory.StabBoundedSkew.exists_compact_superset_stab F E σ B n W n 0 hB hW _ hK
    exact hC.of_isClosed_subset
      (GlobalTheory.StabHaar.isClosed_stabK B W (GlobalTheory.LatHatClosed.isClosed_latHat F E n W hW.lat)) hsub
  · have hk' := (hK k).1 hk
    have e1 : mat (i (k, 1)) = blkMat finSumFinEquiv (mat k) 1 := hi k 1
    have e2 : mat (i (k, 1))⁻¹ = blkMat finSumFinEquiv (mat k⁻¹) 1 := by
      rw [← map_inv, Prod.inv_mk, inv_one]; exact hi k⁻¹ 1
    refine (hK₂ _).2 ⟨fun w => ?_, fun z hz => ?_⟩
    · rw [e1, hθ₂, hθ, blkMat_map _ _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
      show _ * _ = _ * _
      rw [blkMat_mul, blkMat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [e1, e2]
      exact ⟨blkMat_mulVec_mem hL (fun y hy => (hk'.2 y hy).1) hz, blkMat_mulVec_mem hL (fun y hy => (hk'.2 y hy).2) hz⟩
end GlobalTheory.DefSkewStab
