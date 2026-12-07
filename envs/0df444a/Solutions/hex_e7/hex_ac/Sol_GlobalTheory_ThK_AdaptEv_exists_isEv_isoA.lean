-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.exists_isEv_isoA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:44.398717+00:00
-- url     : https://prove2.me/submissions/6e6ff4c0-259f-43e5-a05a-86adb30cf995

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuousStatement
import Definitions.hex_c2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProductStatement
import Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartzStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModelStatement
import Definitions.hex_a0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDarbouxReorderingStatement
import Definitions.hex_e2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanes
import Theorems.hex_8e.hex_8d.Thm_GlobalTheory_ThK_AdaptEv_isEv_restrL
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_28.hex_d0.Thm_GlobalTheory_T_adapted_planes_darboux_reordering
import Theorems.hex_b2.hex_44.Thm_GlobalTheory_T_adapted_planes_double_restriction_model
import Theorems.hex_d8.hex_26.Thm_GlobalTheory_ThK_AdaptEv_prodVac_indicator
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (H : Plane E n n₁)
    (H' : Plane E d d₁) (M : Model σ X W) (M₁ : Model σ X₁ W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    M.IsGood B.ψ → H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ →
    ∃ (Ma : Model σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁), Ma.IsGood B.ψ ∧ IsEv B Ma M₁ H.ι H'.ι (isoA H H') e := by
  intro _ F E _ _ _ _ _ σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hB hX hW hM hH hH' hM₁
  obtain ⟨co, eq, hrat, h1, h2, h2'⟩ := GlobalTheory.T.adapted_planes_double_restriction_model F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M₁ hB hX hW hH hH' hM₁
  obtain ⟨A, hA, hstd⟩ := GlobalTheory.T.adapted_planes_darboux_reordering F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M₁ co eq hB hX hW hH hH' hM₁
    hrat h1 h2 h2'
  let Ma : Model σ X W := ⟨co, fun v => prodVac eq (A v) (M₁.vac v), M.μ, M.dom⟩
  refine ⟨Ma, restrL eq, ⟨hrat, fun v => (hA v).2.2, ?_, hM.haar, hM.dom⟩,
    isEv_restrL B Ma M₁ H.ι H'.ι (isoA H H') eq A h1 h2 (fun v => ⟨(hA v).1, (hA v).2.1⟩) fun _ => rfl⟩
  filter_upwards [hstd, hM₁.std] with v hv hv₁
  show prodVac eq (A v) (M₁.vac v) = _
  rw [hv, hv₁]
  exact prodVac_indicator eq (v.adicCompletionIntegers F : Set (Fv F v))
end GlobalTheory.ThK.AdaptEv
