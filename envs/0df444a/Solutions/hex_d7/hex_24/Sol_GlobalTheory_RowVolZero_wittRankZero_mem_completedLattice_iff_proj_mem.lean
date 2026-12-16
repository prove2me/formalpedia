-- Prove2me | solution 1 for GlobalTheory.RowVolZero.wittRankZero_mem_completedLattice_iff_proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:32:06.511931+00:00
-- url     : https://prove2.me/submissions/9396c936-ea8e-4e21-a600-43207e174ba6

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Theorems.hex_41.hex_11.Thm_GlobalTheory_RowVolZero_hatL_mulVec_rect
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_RowVolZero_inclusion_mulVec_projection_mulVec
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVolZero
namespace GlobalTheory.RowVolZero
theorem _root_.solution {D : D7} {S S₀ : HSp D} (d : HypDec S S₀ 0) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (Λ₀ : Submodule (𝓞 D.host.E) (Fin S₀.rank → D.host.E))
    (hi : ∀ y ∈ Λ₀, d.i₀ *ᵥ y ∈ Λ) (hq : ∀ x ∈ Λ, d.q0 *ᵥ x ∈ Λ₀) (x : Fin S.rank → Lev.EAf D) :
    x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ ↔
      d.q0.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ₀ := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := hatL_mulVec_rect (F := D.host.F) d.q0 Λ Λ₀ hq x hx
    exact h1
  · have h1 := hatL_mulVec_rect (F := D.host.F) d.i₀ Λ₀ Λ hi
      (d.q0.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) *ᵥ x) hx
    rw [inclusion_mulVec_projection_mulVec] at h1
    exact h1
end GlobalTheory.RowVolZero
