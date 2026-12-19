-- Prove2me | solution 1 for UpperTheory.Kd.K4.g3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T20:00:28.574713+00:00
-- url     : https://prove2.me/submissions/a56d876f-d831-43bc-bc41-043f4cdf5fb8

import Definitions.hex_4f.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Ml
import Definitions.hex_f9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTameRelationProjected
import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmoothedZetaClassHodgeTateLawStatement
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubMulAddLeOfUltrametricReplace
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefSpanFinset
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSystemExponentRaiseOfPrimePowSmul
import Definitions.hex_d9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShCocWsumProps
import Definitions.hex_90.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdmissibleWeightedDataMonoCoef
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_d3.hex_6e.Thm_GlobalTheory_K4_shCoc_wsum_props
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_13.hex_49.Thm_GlobalTheory_LengthCommensurable_sup
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_11.Thm_PI_TCS_Tr_sup
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1c.hex_1b.Thm_UpperTheory_Kd_K4_ml


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.Kd UpperTheory.Kd.K4
namespace UpperTheory.Kd.K4
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ)
  (gN : Newform (2 * e + 1)) (A : ValuationSubring Ω) (W : R2 Ω l) (ε : Ω →+* ℂ) (X : Tower Ω ε)
  (pr : X.Fn l → Fin 2 → Qbar l) (N : ℕ) [NeZero N] (cw : ZMod N → Qbar l) (c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ))
  (ψ : ZMod l → Qbar l) (cf : Coef l),
  (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) →
  (∀ r₀, gm r₀ ∈ CongruenceSubgroup.Gamma1 N) → Nat.Coprime l N → l ≠ 2 → 1 ≤ e → (∃ x, cw x ≠ 0) →
  AdmWn ι e gN A W X pr N cw c d gm ψ cf → Continuous W → (∀ s i j, mat W s i j ∈ cf.O) →
  ∃ (c₀ : ℕ) (Y : ∀ r : ℕ, (Ω ≃ₐ[ℚ] Ω) → (ZMod (l ^ r))ˣ → Fin 2 → Qbar l),
    IsZWc X l pr W e ψ N cw c d (2 * e + 1) gm cf c₀ Y ∧
    (∀ r, ShCoc (rhoK W e ψ) (cycMod (F := ℚ) (Ω := Ω) l r)⁻¹ (Y r)) ∧
    (∀ r, Y r = push (redL l r) (Y (r + 1))) ∧ (∀ r y i, Continuous fun s => Y r s y i) ∧ (∀ r s u i, Y r s u i ∈ cf.O) := by
  intro l _ Ω _ _ _ ι e gN A W ε X pr N _ cw c d gm ψ cf hφ hgm hcop hl2 he hcw hadm _hWc _hWO
  obtain ⟨x₀, hx₀⟩ := hcw
  have h3 : ∀ x : ZMod N, AdmissibleNewformZetaData ι e gN A W X pr N x c d gm ψ cf := fun x => hadm.1 x₀ hx₀
  have hml := fun x : ZMod N => UpperTheory.Kd.K4.ml l Ω ι e gN A W ε X pr N x c d gm ψ cf hgm hcop hl2 he hφ (h3 x)
  choose c₁ hc₁ using hml
  let C : ℕ := Finset.univ.sup c₁
  have hC : ∀ x, c₁ x ≤ C := fun x => Finset.le_sup (f := c₁) (Finset.mem_univ x)
  have hY := fun x : ZMod N => hc₁ x C (hC x)
  choose Yx hZ hS hP hCt hO using hY
  obtain ⟨k1, k2, k3, k4⟩ := GlobalTheory.K4.shCoc_wsum_props l Ω (rhoK W e ψ) cf (ZMod N) cw Yx hS hP hCt hO hadm.2
  refine ⟨C, fun r s y => ∑ x, cw x • Yx x r s y, ⟨Yx, hZ, fun r s y => rfl⟩, k1, k2, k3, k4⟩
end UpperTheory.Kd.K4
