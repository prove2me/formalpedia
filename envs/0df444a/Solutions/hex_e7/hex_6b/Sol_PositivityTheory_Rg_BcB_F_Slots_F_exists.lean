-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Slots.F_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:25:40.661872+00:00
-- url     : https://prove2.me/submissions/a06e5f04-9a35-4968-92f9-7ae75951aa9d

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PPositions
import Theorems.hex_f0.hex_a6.Thm_PositivityTheory_Rg_BcB_F_Slots_loc_thF_congr
import Theorems.hex_04.hex_63.Thm_PositivityTheory_Rg_BcB_F_Slots_exists_lift
import Theorems.hex_99.hex_1d.Thm_PositivityTheory_Rg_BcB_F_Slots_ev_dite
import Theorems.hex_be.hex_f8.Thm_PositivityTheory_Rg_BcB_F_Slots_cP_eq_of_not_split
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_CompanionTheory_EulerV_exists_lift
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_CompanionTheory_SuppFinTw_conj_not_mem
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EulerTw_Comm_thF_thF
import Theorems.hex_35.hex_34.Thm_GlobalTheory_SmallThetaModules_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Slots
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Slots
theorem _root_.solution {n : ℕ} {S : Set (Pl E)} (hS : IsSection S) (y : ∀ i : Slot S, GLw n i.pl)
    (hy : ∀ᶠ i in cofinite, y i ∈ GlobalTheory.LFun.KGL i.pl n) : ∃ g : GL (Fin n) (Af E), ∀ i, cpn n i g = y i := by
  have hy1 : ∀ᶠ w : {w // w ∈ S} in cofinite, y (.inl w) ∈ GlobalTheory.LFun.KGL w.1 n :=
    Sum.inl_injective.tendsto_cofinite.eventually hy
  have hy2 : ∀ᶠ w : {w // w ∈ S ∧ IsSplitAt w} in cofinite, y (.inr w) ∈ GlobalTheory.LFun.KGL w.1 n :=
    Sum.inr_injective.tendsto_cofinite.eventually hy
  obtain ⟨g₁, h₁⟩ := exists_lift (n := n) _ (ev_dite (fun w => y (.inl w)) hy1)
  obtain ⟨g₂, h₂⟩ := exists_lift (n := n) _ (ev_dite (fun w => y (.inr w)) hy2)
  have hS1 : ∀ w : Pl E, w ∈ S → loc n w (thF E n g₂) = 1 := by
    intro w hw
    have hn : ¬ (cP w ∈ S ∧ IsSplitAt (cP w)) := by
      rintro ⟨hc, hsp⟩
      by_cases hw' : IsSplitAt w
      · exact GlobalTheory.CompanionTheory.SuppFinTw.conj_not_mem hS hw hw' hc
      · rw [cP_eq_of_not_split hw'] at hsp
        exact hw' hsp
    have h0 : loc n (cP w) g₂ = loc n (cP w) 1 := by
      rw [h₂, map_one]
      exact dif_neg hn
    rw [loc_thF_congr w h0, map_one, map_one]
  have hS2 : ∀ w : Pl E, w ∈ S → IsSplitAt w → loc n w (thF E n g₁) = 1 := by
    intro w hw hsp
    have h0 : loc n (cP w) g₁ = loc n (cP w) 1 := by
      rw [h₁, map_one]
      exact dif_neg (GlobalTheory.CompanionTheory.SuppFinTw.conj_not_mem hS hw hsp)
    rw [loc_thF_congr w h0, map_one, map_one]
  refine ⟨g₁ * thF E n g₂, fun i => ?_⟩
  rcases i with w | w
  · show loc n w.1 (g₁ * thF E n g₂) = y (.inl w)
    rw [map_mul, hS1 w.1 w.2, mul_one, h₁]
    exact dif_pos w.2
  · show loc n w.1 (thF E n (g₁ * thF E n g₂)) = y (.inr w)
    rw [map_mul, map_mul, GlobalTheory.EulerTw.Comm.thF_thF, hS2 w.1 w.2.1 w.2.2, one_mul, h₂]
    exact dif_pos w.2
end PositivityTheory.Rg.BcB.F.Slots
