-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.sigThConst_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:59.524892+00:00
-- url     : https://prove2.me/submissions/1376d400-0342-41e4-b957-b8061bb9a2a5

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstOf
import Theorems.hex_29.hex_22.Thm_PositivityTheory_ThKEnd_Orth_chrW_inv_ne
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution (hP : TriplePair) (hN : GoodNe) (hC : ConstOfGood) (h1 : LocDecomp) (h2 : PairLoc) (h3 : ThAut) :
    SigThConst := by
  classical
  intro F E _ _ _ _ _ σ B a a' G X om om' hT f hf hr μ D hμ hD
  obtain ⟨p, p', -⟩ := hP F E σ B a a' G X om om' hT
  have ha' : 2 ≤ a' := by have := hT.geo.aBig; omega
  have ha : 2 ≤ a := by have := hT.geo.lt; omega
  have g : ∀ v ∉ insert B.v₁ X.T, SplitsFully E v → X.Good v ∧ v ≠ B.v₁ := fun v hv hs =>
    ⟨⟨fun h => hv (Finset.mem_insert_of_mem h), hs⟩, fun h => hv (h ▸ Finset.mem_insert_self _ _)⟩
  refine ⟨fun Ψ hΨ => ?_, fun Ψ hΨ => ?_⟩
  · obtain ⟨c, i⟩ := h3 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p μ D hμ hD f hr Ψ hΨ
    refine hC F E σ B a G.V _ _ hT.base hT.geo.hV ha (insert B.v₁ X.T) _ c i fun v hv hs u hu x => ?_
    obtain ⟨⟨t⟩, ht⟩ := hN F E σ B a a' G X om om' hT v (g v hv hs).1
    exact h2 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p _ _ _ _ _ _ _ _ p' rfl rfl v t (chrW_inv_ne (ht t)) μ D hμ hD f
      (h1 F E σ B a a' G X om om' hT f hf hr v (g v hv hs).1 (g v hv hs).2).2 Ψ hΨ u hu x
  · obtain ⟨c, i⟩ := h3 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p' μ D hμ hD f hr Ψ hΨ
    refine hC F E σ B a' G.V' _ _ hT.base hT.geo.hV' ha' (insert B.v₁ X.T) _ c i fun v hv hs u hu x => ?_
    obtain ⟨⟨t⟩, ht⟩ := hN F E σ B a a' G X om om' hT v (g v hv hs).1
    exact h2 F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p' _ _ _ _ _ _ _ _ p (add_comm _ _) rfl v t (ht t) μ D hμ hD f
      (h1 F E σ B a a' G X om om' hT f hf hr v (g v hv hs).1 (g v hv hs).2).1 Ψ hΨ u hu x
end PositivityTheory.ThKEnd.Orth
