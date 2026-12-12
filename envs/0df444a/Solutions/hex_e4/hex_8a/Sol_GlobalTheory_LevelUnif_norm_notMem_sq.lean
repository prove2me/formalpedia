-- Prove2me | solution 1 for GlobalTheory.LevelUnif.norm_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:07:47.19871+00:00
-- url     : https://prove2.me/submissions/0a33ac3d-7cf9-4c45-86c3-be033d76a733

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_f4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalCharacterConductorOneExists
import Definitions.hex_4f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIdAtOfSupp
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonemptyColCh
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_50.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryCommutationTwist
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_03.hex_93.Thm_Formalism_MainNotions_BridgeLemma_image_plOver
import Theorems.hex_37.hex_a1.Thm_Formalism_MainNotions_BridgeLemma_injOn_asIdeal
import Theorems.hex_0d.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_span_isMaximal
import Theorems.hex_8c.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_span_ne_bot
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard
import Theorems.hex_33.hex_e5.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_span_ne_bot
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_2c.hex_a9.Thm_GlobalTheory_Mem_Pre_g_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.LevelUnif
open GlobalTheory.LocMod.PinEx GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum GlobalTheory.SplitWeil GlobalTheory.SymChain
open GlobalTheory.FinPl (SplitPt)
open Formalism.L2.NTheta (IsIdemAt)
namespace GlobalTheory.LevelUnif
theorem _root_.solution {D : D7} {PP : Pl D.host.E} (h : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) :
    ((Formalism.L2.Col.qOf PP : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ^ 2 := by
  have hspl : ∀ k, Formalism.MainNotions.S.SplitsCompl D.host.E (D.host.g k) := by
    intro k
    have hp := D.host.g_prime k
    have := Formalism.MainNotions.BridgeLemma.span_isMaximal hp
    apply Formalism.MainNotions.S.splitsCompl_of_ncard _ _ hp
    rw [← IsDedekindDomain.coe_primesOverFinset (Formalism.MainNotions.BridgeLemma.span_ne_bot hp) (𝓞 D.host.E), ← Formalism.MainNotions.BridgeLemma.image_plOver _ hp,
      (Formalism.MainNotions.BridgeLemma.injOn_asIdeal _ _).ncard_image]
    exact D.nd.g_split k
  rw [Nat.cast_mul] at h
  obtain ⟨k, hk⟩ : ∃ k, ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal :=
    (PP.isPrime.mem_or_mem h).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨h1, h2⟩ := hspl k _ PP.isMaximal hk
  unfold Formalism.L2.Col.qOf
  rw [h1]
  exact h2
end GlobalTheory.LevelUnif
