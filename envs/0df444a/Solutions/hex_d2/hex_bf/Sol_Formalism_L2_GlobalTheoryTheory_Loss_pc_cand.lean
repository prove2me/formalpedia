-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pc_cand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:55:26.277653+00:00
-- url     : https://prove2.me/submissions/ad3a488b-9e10-49be-a4f2-05784e3a638f

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_f3.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_rho_nonneg
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos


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
theorem _root_.solution (hK : K.Nonneg) (hCr : 1 ≤ Cr) (p : ℕ) (hpp : p.Prime) (hc0 : G.IsResidueClassZero D p) (hpX : (p : ℝ) < L.sc.X')
    (h : ¬ NoGain X K Cr p) :
    G.Cand D L K p ∧ G.Sig X K (G.aL L) (G.bL L) p ≤ L.sc.x ^ (-L.sc.eps) := by
  have hρ := pc_rho_nonneg K hK L
  have hX : 0 < L.sc.X' := (Lnk.sc_pos L.sc).2.2.2.1
  have hlt : (p : ℝ) < L.sc.X' * (1 + Cr * G.rhoB D K L.sc) := by
    have : 0 ≤ Cr * G.rhoB D K L.sc := mul_nonneg (by linarith) hρ
    nlinarith
  have h1 : ¬ ((addOrderOf (G.hP D p) : ℝ) < L.sc.x ^ (L.sc.eps / 4)) :=
    fun hh => h (Or.inl ⟨hlt, hc0, Or.inl hh⟩)
  have h2 : ¬ (L.sc.p0 D.R.k ≤ (p : ℝ) ∧ ∃ i : ℕ, 1 ≤ i ∧ |(p : ℝ) ^ i - L.sc.X'| ≤ G.rhoB D K L.sc * L.sc.X') :=
    fun hh => h (Or.inl ⟨hlt, hc0, Or.inr (Or.inl hh)⟩)
  have hc : G.Cand D L K p := by
    refine ⟨hpp, hpX, hc0, not_lt.1 h1, fun hp0 hb => h2 ⟨hp0, ?_⟩⟩
    obtain ⟨-, -, d, hd, hb1, hb2⟩ := hb
    refine ⟨d, hd, abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith
    · nlinarith
  refine ⟨hc, ?_⟩
  by_contra hs
  exact h (Or.inl ⟨hlt, hc0, Or.inr (Or.inr ⟨hc, not_le.1 hs⟩)⟩)
end Formalism.L2.GlobalTheoryTheory.Loss
