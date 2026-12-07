-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.side_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:35.164374+00:00
-- url     : https://prove2.me/submissions/c343774c-8116-4d00-85b6-f4cf2e96bed8

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Theorems.hex_f2.hex_cd.Thm_P2M_PositivityTheory_ThKG_Loc_I_add__8b2eccb09238
import Theorems.hex_e4.hex_0c.Thm_PositivityTheory_ThKG_Loc_one_line
import Theorems.hex_fb.hex_1d.Thm_PositivityTheory_ThKG_Loc_one_kinf
import Theorems.hex_08.hex_89.Thm_PositivityTheory_ThKG_Loc_Cross_symm
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_83.hex_07.Thm_PositivityTheory_ThKG_Loc_uat_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
variable {om : Rep σ Y W} {χX χW : Chr F E} {r s r' s' : ℕ} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {n₂ : ℕ} {Y₂ : Spc F E n₂} {M₂ : Model σ Y₂ W} {om₂ : Rep σ Y₂ W} {χX₂ χW₂ : Chr F E} {r₂ s₂ r₂' s₂' : ℕ}
  {pi₂ : SInf F (Fin n₂ × Fin d) →ₗ[ℂ] P} {p₂ : ∀ v, Fl F v n₂ d →ₗ[ℂ] Q v}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (H : Hyp) (hp : IsPair B M χX χW om r s r' s') (hp₂ : IsPair B M₂ χX₂ χW₂ om₂ r₂ s₂ r₂' s₂')
    (c : Cross B M om M₂ om₂ pi p pi₂ p₂) (o₂ : ∀ v, (SB _).map (p₂ v) = ⊤) (oi₂ : (M₂.Pol B.ψ B.emb).map pi₂ = ⊤)
    (oi : (M.Pol B.ψ B.emb).map pi = ⊤) {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} (le : ∀ v, S v ≤ SB _)
    (onto : ∀ v ξ, ∃ x ∈ S v, p v x = ξ)
    (stab : ∀ v, ∀ h ∈ UAt σ W (evFin F v), ∀ x ∈ S v, ∀ x' ∈ SB _, Acts (evFin F v) (om (1, h)) x x' → x' ∈ S v)
    (𝓒 : Submodule ℂ (Fn F n d)) (h1 : ∀ (f : SInf F _) φ, admitted M S φ → pure f φ ∈ 𝓒) (h2 : ∀ Φ ∈ 𝓒, Φ ∈ schA F _ ∧ M.Conv om Φ)
    (cont : ∀ φ, admitted M S φ → ∀ h, Continuous fun f : SInf F (Fin n × Fin d) => M.I om (pure f φ) h)
    (kill : ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ, admitted M S φ → (pi f = 0 ∨ ∃ v, p v (φ v) = 0) → M.I om (pure f φ) = 0) :
    Side B M om pi p S := by
  have A := fun v => (H.acts F E σ B _ _ _ _ M _ _ om _ _ _ _ hp v).1 1 uat_one
  have A₂ := fun v => (H.acts F E σ B _ _ _ _ M₂ _ _ om₂ _ _ _ _ hp₂ v).1 1 uat_one
  have O₂ := H.op F E σ B _ _ _ _ M₂ _ _ om₂ _ _ _ _ hp₂ 1 uat_one
  refine ⟨hp.good, le, onto, fun ξ => Submodule.mem_map.1 (oi ▸ Submodule.mem_top), fun v h hh x hx => ?_,
    ⟨𝓒, h1, fun Φ a Ψ b => I_add₂ hp.weil (h2 Φ a).1 (h2 Ψ b).1 (h2 Φ a).2 (h2 Ψ b).2⟩, cont, kill,
    fun v h hh a ha b hb a' ha' b' hb' x y e => ?_, fun γ hγ a ha b hb a' b' x y e => ?_, fun k hk a ha b hb a' b' x y e => ?_,
    fun h hh => ?_, fun δ hδ T hT => H.lie F E σ B _ _ _ _ M _ _ om _ _ _ _ hp 1 one_line δ hδ T hT, H.uniq F _⟩
  · obtain ⟨x', ⟨h3, h4⟩, -⟩ := A v h hh x (le v hx)
    exact ⟨x', stab v h hh x hx x' h3 h4, h4⟩
  · obtain ⟨z, hz, ez⟩ := Submodule.mem_map.1 (o₂ v ▸ Submodule.mem_top : p v a ∈ (SB _).map (p₂ v))
    obtain ⟨z', ⟨h3, h4⟩, -⟩ := A₂ v h hh z hz
    rw [c.fin v h hh a ha z hz a' ha' z' h3 x h4 ez.symm, c.fin v h hh b hb z hz b' hb' z' h3 y h4 (e ▸ ez.symm)]
  · obtain ⟨z, hz, ez⟩ := Submodule.mem_map.1 (oi₂ ▸ Submodule.mem_top : pi a ∈ (M₂.Pol B.ψ B.emb).map pi₂)
    choose T hT _ using fun t : ℝ => O₂ _ (hγ.2 (Multiplicative.ofAdd t))
    obtain ⟨z', -, h4, -⟩ := H.lie F E σ B _ _ _ _ M₂ _ _ om₂ _ _ _ _ hp₂ 1 one_line γ hγ T hT z hz
    rw [c.lie γ hγ a ha z hz a' z' x h4 ez.symm, c.lie γ hγ b hb z hz b' z' y h4 (e ▸ ez.symm)]
  · obtain ⟨z, hz, ez⟩ := Submodule.mem_map.1 (oi₂ ▸ Submodule.mem_top : pi a ∈ (M₂.Pol B.ψ B.emb).map pi₂)
    obtain ⟨T, hT, -⟩ := O₂ k hk.1
    rw [c.cpt k hk a ha z hz a' _ x (hT.2 z) ez.symm, c.cpt k hk b hb z hz b' _ y (hT.2 z) (e ▸ ez.symm)]
  · obtain ⟨T, hT, hT'⟩ := H.op F E σ B _ _ _ _ M _ _ om _ _ _ _ hp 1 uat_one h hh
    exact ⟨T, hT, hT' (one_kinf _)⟩
end PositivityTheory.ThKG.Loc
