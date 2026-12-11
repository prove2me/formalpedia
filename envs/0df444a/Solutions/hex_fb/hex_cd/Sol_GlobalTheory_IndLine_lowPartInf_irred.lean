-- Prove2me | solution 1 for GlobalTheory.IndLine.lowPartInf_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:47:14.643288+00:00
-- url     : https://prove2.me/submissions/de9a8cad-a89a-4dbb-8702-07512e2a1889

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImageStatement
import Definitions.hex_cd.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerUpperFixedPartStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeLeFixedDegreeStatement
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedPartIrreducibleStatement
import Definitions.hex_f0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleDense
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_IndLine_fixPart_le_pol
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_T_fixed_part_irreducible
import Theorems.hex_33.hex_e3.Thm_GlobalTheory_T_low_degree_le_fixed_degree
import Theorems.hex_5a.hex_43.Thm_GlobalTheory_T_low_part_le_fixed_part_image
import Theorems.hex_22.hex_5f.Thm_GlobalTheory_T_stabilizer_upper_fixed_part
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ N : Submodule ℂ R.Pi, N ≤ lowPartInf B G.M R.p →
        (∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
          Acts (evI F) (om (1, k)) f f₁ → R.p f ∈ N → R.p f₁ ∈ N) →
        N = ⊥ ∨ N = lowPartInf B G.M R.p := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM N hNV hN
  have hA := GlobalTheory.T.low_part_le_fixed_part_image hK F E σ B a a' G X om om' R Rf hM
  have hB := GlobalTheory.T.stabilizer_upper_fixed_part hK F E σ B a a' G X om om' hM.triple (lowDegInf B G.M R.p)
  have hC := GlobalTheory.T.fixed_part_irreducible hK F E σ B a a' G X om om' hM.triple (lowDegInf B G.M R.p)
    (GlobalTheory.T.low_degree_le_fixed_degree hK F E σ B a a' G X om om' R Rf hM)
  have hP := fixPart_le_pol B G.M om (lowDegInf B G.M R.p)
  rcases hC (fixPart B G.M om (lowDegInf B G.M R.p) ⊓ N.comap R.p) inf_le_left
      (fun k hk f hf f₁ h1 => ⟨hB k hk f hf.1 f₁ h1, hN k hk f (hP hf.1) f₁ h1 hf.2⟩) with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := hA (hNV hx)
    have hf' : f ∈ fixPart B G.M om (lowDegInf B G.M R.p) ⊓ N.comap R.p := ⟨hf, hx⟩
    rw [h, Submodule.mem_bot] at hf'
    rw [hf', map_zero]
    exact Submodule.zero_mem _
  · right
    refine le_antisymm hNV fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := hA hx
    rw [← h] at hf
    exact hf.2
end GlobalTheory.IndLine
