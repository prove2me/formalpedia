-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.one_le_NGPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:59:52.240889+00:00
-- url     : https://prove2.me/submissions/845ea63f-2848-4960-996b-44d9c800ff51

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_03.hex_c5.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_prod_sq_ge
import Theorems.hex_04.hex_f8.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_rd_pos
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution (TT : ℕ) (γ : Formalism.FourierDecayAlt.PN.Pts D.host.E D.R.rS) (o : 𝓞 D.host.E)
    (ho : o ∈ dI D ^ (2 * D.R.rS * (D.R.rS + 1))) (hG : (o : D.host.E) = GPt TT γ) (h0 : GPt TT γ ≠ 0) :
    1 ≤ NGPt D.host.rdE TT γ := by
  unfold NGPt
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Formalism.MainNotions.LatticeGluingRadicals.d_card D]
  have hsq := prod_sq_ge _ o ho (by rw [hG]; exact h0)
  rw [hG, Finset.prod_pow] at hsq
  have hP0 : 0 ≤ ∏ w : InfinitePlace D.host.E, w (GPt TT γ) := Finset.prod_nonneg fun w _ => w.1.nonneg _
  have hrd := rd_pos (D := D)
  have hX : (D.host.rdE ^ D.R.f) ^ (2 * D.R.rS * (D.R.rS + 1)) ≤ ∏ w : InfinitePlace D.host.E, w (GPt TT γ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) hP0 two_ne_zero).1 ?_
    rw [← pow_mul, mul_comm _ 2]
    exact hsq
  have e : (D.host.rdE ^ (2 * D.R.rS * (D.R.rS + 1))) ^ D.R.f = (D.host.rdE ^ D.R.f) ^ (2 * D.R.rS * (D.R.rS + 1)) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [inv_pow, ← div_eq_inv_mul, one_le_div (by positivity), e]
  exact hX
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
