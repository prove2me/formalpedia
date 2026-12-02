-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.firstHyp_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:30.913758+00:00
-- url     : https://prove2.me/submissions/2bd454ee-a1f0-49e1-8b23-cfd4927321cd

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_60.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_mem_Ps
import Theorems.hex_d7.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_drop_iff
import Theorems.hex_c8.hex_0e.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord__08969f221dac
import Theorems.hex_5d.hex_78.Thm_Formalism_HC_Frame_addOrderOf_h_dvd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e4.hex_6b.Thm_UpperTheory_even_addOrderOf_hP_of_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (hT : ∀ u, ¬ InertK D (D.mem u).A.T) (P : Par) (tie : ParTie P L K C bo Cr) :
    FirstHyp P (PsAt L) (clAt X K) := by
  classical
  intro p hp hcl
  obtain ⟨-, hpp, hI⟩ := pc_mem_Ps.1 hp
  have hXp : P.Xp = L.sc.X' := by
    unfold Par.Xp Formalism.LFunctionChainParameters.LErr.XpTx Scale.X'
    rw [tie.x, tie.ε]
  unfold clAt at hcl
  split_ifs at hcl with h1 h2 h3
  have hd : p ∈ L.drop := h1
  have hN := (pc_drop_iff H hT hp).1 hd
  rcases hN with ⟨hlt, hc0, h | h | h⟩ | h | h | h
  · left
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      rw [tie.Y]; exact hlt.le
    · obtain ⟨hl, ho⟩ := pc_ord' D P.e₂ tie.e₂ p hpp hc0
      rw [tie.x, tie.ε]
      refine ⟨hl, lt_of_le_of_lt ?_ h⟩
      rw [ho]
      exact_mod_cast Nat.le_of_dvd (addOrderOf_pos _) (D.R.toFrame.addOrderOf_h_dvd (G.hP D p))
  · right
    obtain ⟨hp0, i, hi, hab⟩ := h
    refine ⟨?_, i, hi, ?_, ?_⟩
    · rw [tie.p₀]; exact Nat.ceil_le.2 hp0
    · rw [hXp, tie.ρ]
      have := (abs_le.1 hab).1
      nlinarith
    · rw [hXp, tie.ρ]
      have := (abs_le.1 hab).2
      nlinarith
  · exact absurd h h3
  · exact absurd h h2
  · exact absurd hI.symm h
  · left
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (le_max_right _ _)
      have hXpp : P.Xpp = L.sc.X'' D.R.n := by
        unfold Par.Xpp Par.n Formalism.LFunctionChainParameters.LErr.XppTx Formalism.LFunctionChainParameters.LErr.wppTx Formalism.LFunctionChainParameters.LErr.bpTx Formalism.LFunctionChainParameters.LErr.aTx
          Formalism.LFunctionChainParameters.LErr.bTx Formalism.LFunctionChainParameters.LErr.XpTx Scale.X'' Scale.w'' Scale.b' Scale.a Scale.b Scale.L Scale.X'
        rw [tie.x, tie.ε, tie.nA]
      rw [hXpp]; exact not_lt.1 h2
    · obtain ⟨hl, ho⟩ := pc_ord' D P.e₂ tie.e₂ p hpp h.1
      refine ⟨hl, ?_⟩
      have h0 : D.R.h (G.hP D p) = 0 := (UpperTheory.even_addOrderOf_hP_of_pow_le.1 D.R (G.hP D p) h.2.1).1
      rw [ho, h0, addOrderOf_zero, tie.x, tie.ε, Nat.cast_one]
      exact Real.one_lt_rpow L.sc.one_lt_alt (by linarith [L.sc.eps_pos])
end Formalism.L2.GlobalTheoryTheory.Loss
