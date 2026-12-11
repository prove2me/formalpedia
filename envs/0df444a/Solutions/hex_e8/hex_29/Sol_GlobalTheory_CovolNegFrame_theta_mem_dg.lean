-- Prove2me | solution 1 for GlobalTheory.CovolNegFrame.theta_mem_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:01:17.899252+00:00
-- url     : https://prove2.me/submissions/a2cc0cbe-2030-4554-a850-1774b4085320

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrameCongruenceSubgroup
import Theorems.hex_68.hex_cd.Thm_GlobalTheory_CovolNegFrame_dgM_mul
import Theorems.hex_eb.hex_99.Thm_GlobalTheory_CovolNegFrame_dgM_transpose
import Theorems.hex_00.hex_ef.Thm_GlobalTheory_CovolNegFrame_cj_dgM
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_9d.hex_db.Thm_Formalism_FourierDecayAlt_P_S6x2_trace_conj
import Theorems.hex_c1.hex_bb.Thm_Formalism_FourierDecayAlt_P_S6x4_trace_conj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_3a.Thm_GlobalTheory_CuspBasis_isSkew_conj
import Theorems.hex_eb.hex_89.Thm_GlobalTheory_DiagDifferent_trace_conj
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FrameIndep_blk_cjW
import Theorems.hex_db.hex_a7.Thm_GlobalTheory_FrameIndep_isSkew_conj
import Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovolNegFrame
open GlobalTheory.FrameIndep
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CovolNegFrame
theorem _root_.solution {ι : Type} [Fintype ι] {r : ℕ} (d : ι → Fin r → ℝ) (hd : ∀ t a, d t a * d t a = 1)
    (Y : WW ι r) (hY : ∀ t, (blk Y t).trace = 0 ∧ IsSkew (dgM (d t)) (blk Y t)) (t : ι) :
    (blk (cjW (fun t => dgM (d t)) (fun t => dgM (d t)) Y) t).trace = 0 ∧
      IsSkew (dgM (d t)) (blk (cjW (fun t => dgM (d t)) (fun t => dgM (d t)) Y) t) := by
  rw [blk_cjW]
  refine ⟨by rw [trace_conj (dgM_mul (hd t))]; exact (hY t).1,
    isSkew_conj (dgM_mul (hd t)) (dgM_mul (hd t)) ?_ (hY t).2⟩
  rw [dgM_transpose, cj_dgM, dgM_mul (hd t), Matrix.one_mul]
end GlobalTheory.CovolNegFrame
