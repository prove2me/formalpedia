-- Prove2me | solution 1 for PositivityTheory.ThKF.inf_uniq2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:24.383317+00:00
-- url     : https://prove2.me/submissions/656cb7b6-0811-4e7d-8da8-9b44f27f9d4b

import Definitions.hex_d7.hex_8f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RealTrans
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_5c.hex_bc.Thm_PositivityTheory_ThKF_exists_linop
import Theorems.hex_26.hex_52.Thm_PositivityTheory_ThKF_max_uniq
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
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) {n d : ℕ} {Y : Spc F E n}
    {W : Spc F E d} {M : Model σ Y W} {χ χ' : Chr F E} {o : Rep σ Y W} {r s r' s' : ℕ} (hp : IsPair B M χ χ' o r s r' s')
    (hH : PositivityTheory.ThKR.JoinAt B M o) {N N'}
    (h1 : Maximal (fun P => GlobalTheory.Published.ThetaSubInf M B.ψ B.emb o P ∧ P ≠ M.Pol B.ψ B.emb) N)
    (h2 : Maximal (fun P => GlobalTheory.Published.ThetaSubInf M B.ψ B.emb o P ∧ P ≠ M.Pol B.ψ B.emb) N') : N = N' := by
  have H := hH N N' h1.1.1 h2.1.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1.1.1
  obtain ⟨b1, -, -, b4, b5⟩ := h2.1.1
  have st : ∀ i, ∀ f ∈ N ⊔ N', ∀ y, RInf B o i f y → y ∈ N ⊔ N' := fun i f hf y hy => by
    obtain ⟨A, hA⟩ := exists_linop hO hL hQ hp i
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
    rw [((hA ⟨u + w, add_mem (a1 hu) (b1 hw)⟩).2 y).1 hy,
      show (⟨u + w, add_mem (a1 hu) (b1 hw)⟩ : M.Pol B.ψ B.emb) = ⟨u, a1 hu⟩ + ⟨w, b1 hw⟩ from rfl, map_add]
    have x1 := ((hA ⟨u, a1 hu⟩).2 _).2 rfl
    have x2 := ((hA ⟨w, b1 hw⟩).2 _).2 rfl
    rcases i with γ | k
    exacts [Submodule.add_mem_sup (a4 γ γ.2 u hu _ x1) (b4 γ γ.2 w hw _ x2),
      Submodule.add_mem_sup (a5 k k.2 u hu _ x1) (b5 k k.2 w hw _ x2)]
  exact max_uniq ⟨sup_le a1 b1, fun γ hγ f hf y e => Submodule.mem_sup_left (a2 γ hγ f hf y e),
    fun k hk f hf y e => Submodule.mem_sup_left (a3 k hk f hf y e), fun γ hγ => st (.inl ⟨γ, hγ⟩), fun k hk => st (.inr ⟨k, hk⟩)⟩
    H h1 h2
end PositivityTheory.ThKF
