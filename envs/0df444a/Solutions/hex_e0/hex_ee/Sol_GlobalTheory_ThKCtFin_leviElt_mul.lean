-- Prove2me | solution 1 for GlobalTheory.ThKCtFin.leviElt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:13:29.073353+00:00
-- url     : https://prove2.me/submissions/4e2921d2-7a1c-4e26-90ff-d4817e29d30d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwistStatement
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecompositionStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionMaximalCompactTwistStatement
import Definitions.hex_6f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleFiniteDecompositionStatement
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBoundedStatement
import Definitions.hex_aa.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneTwistConstantTerm
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_T_exists_levi_element_adapted
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_T_levi_element_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin
namespace GlobalTheory.ThKCtFin
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hT : IsTriple B G X om om') {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}
    (hA : H'.IsAdapted σ B G.W W₁ i₀ i₁) (t s : (AE F E)ˣ) :
    leviElt σ G.W W₁ H' (t * s) = leviElt σ G.W W₁ H' t * leviElt σ G.W W₁ H' s := by
  have ex := fun t => GlobalTheory.T.exists_levi_element_adapted F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA t
  obtain ⟨t1, t2, t3⟩ := isLevi_leviElt (ex t)
  obtain ⟨s1, s2, s3⟩ := isLevi_leviElt (ex s)
  have hm : ∀ {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g g' : UA σ J), mat (g * g') = mat g * mat g' := fun _ _ => rfl
  refine GlobalTheory.T.levi_element_unique F E σ B _ _ _ G.W hT.geo.hW d₁ W₁ H' i₀ i₁ hA (t * s) _ _ (isLevi_leviElt (ex (t * s))) ⟨?_, ?_, ?_⟩
  · rw [hm, ← Matrix.mulVec_mulVec, s1, Matrix.mulVec_smul, t1, smul_smul, Units.val_mul, mul_comm]
  · rw [hm, ← Matrix.mulVec_mulVec, s2, Matrix.mulVec_smul, t2, smul_smul, mul_inv_rev, Units.val_mul, map_mul]
  · rw [hm, Matrix.mul_assoc, s3, ← Matrix.mul_assoc, t3, Matrix.mul_assoc, ← hm, mul_one]
end GlobalTheory.ThKCtFin
