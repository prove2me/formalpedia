-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.br_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:13.620159+00:00
-- url     : https://prove2.me/submissions/6a491653-7ca2-4c1d-ab0f-cb3a0986d907

import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_08.hex_89.Thm_PositivityTheory_ThKG_Loc_Cross_symm
import Theorems.hex_6a.hex_88.Thm_PositivityTheory_ThKG_Loc_law_par
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
  {M : Model σ Y W} {om : Rep σ Y W} {M₁ : Model σ Y₁ W₁} {om₁ : Rep σ Y₁ W₁} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (ex : ∀ h₁ : UA σ W₁.J, ∃ m : UA σ W.J, IsLevi H' 1 h₁ m) (pol : ∀ f ∈ M.Pol B.ψ B.emb, L f ∈ M₁.Pol B.ψ B.emb)
    (mapS : ∀ v, ∀ x ∈ S v, Λ v x ∈ S₁ v)
    (fac : ∀ φ, admitted M S φ → ∀ v₀, ∃ (c : ℂ) (ψ : ∀ v, Fl F v n₁ d₁), c ≠ 0 ∧ admitted M₁ S₁ ψ ∧ (∀ v, ∃ a : ℂ, Λ v (φ v) = a • ψ v) ∧
      ∀ (f : SInf F _), ∀ x ∈ S v₀, Ev (pure f (Function.update φ v₀ x)) = c • pure (L f) (Function.update ψ v₀ (Λ v₀ x)))
    {C : ℂ} (hC : C ≠ 0)
    (comp : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, admitted M S φ → ∃ T : UA σ W.J → ℂ, HasLaw W₁ H' χ r T ∧
      (∀ u ∈ unip σ W H', ∀ h, T (u * h) = T h) ∧ (M.I om (pure f φ) = 0 → T = 0) ∧
      ∀ h₁ m, IsLevi H' 1 h₁ m → ∀ h, T (m * h) = C * M₁.I om₁ (Ev (om (1, h) (pure f φ))) h₁) :
    Br B M om M₁ om₁ H' χ r S S₁ Ev L Λ := by
  have one : ∀ Φ, om (1, 1) Φ = Φ := fun Φ => by rw [Prod.mk_one_one, map_one]; rfl
  refine ⟨pol, mapS, fac, fun f hf φ a h0 => funext fun h₁ => ?_, fun f hf φ a t h₁ m hl u hu h' => ?_⟩
  · obtain ⟨T, -, -, h3, h4⟩ := comp f hf φ a
    obtain ⟨m, hm⟩ := ex h₁
    have := h4 h₁ m hm 1
    rw [h3 h0, one] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hC
  · obtain ⟨T, h1, h2, -, h4⟩ := comp f hf φ a
    obtain ⟨m', hm'⟩ := ex h'
    obtain ⟨l, hl'⟩ := ex (h' * h₁)
    have k := law_par h1 h2 hl hu hm' hl'
    have k2 := h4 _ l hl' 1
    rw [mul_one, one] at k2
    rw [h4 h' m' hm', k2] at k
    apply mul_left_cancel₀ hC
    rw [k]; ring
end PositivityTheory.ThKG.Loc
