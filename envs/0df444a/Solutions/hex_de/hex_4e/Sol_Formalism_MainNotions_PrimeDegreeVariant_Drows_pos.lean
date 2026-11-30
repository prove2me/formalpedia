-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.Drows_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:38:29.603434+00:00
-- url     : https://prove2.me/submissions/398e0a97-8227-4c5d-ac58-46e2db6ebf53

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_30.hex_fe.Thm_Formalism_MainNotions_PrimeDegreeVariant_nbar_pos
import Theorems.hex_09.hex_c0.Thm_Formalism_MainNotions_PrimeDegreeVariant_normSq_det_first_block_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) (hTt : adm3_alt Y) (hR : RowTensorMultiplicity Y) (h3 : PointsLemma Y C)
    (hδ : C * frg D ≤ 1 / 3) (h0 : RowsExistSmall X) : RowsExistSharp D := by
  obtain ⟨labT, hl, hg⟩ := hTt
  obtain ⟨lab, mult, hm, hs, -, -⟩ := hR
  have hD0 := normSq_det_first_block_pos h0
  have hnb := nbar_pos D
  have hn : 0 < nS Y.T Y.Ps (lab (D.what₂.ft0 ⟨0, hD0⟩)) := by
    by_contra hz
    have hz' : nS Y.T Y.Ps (lab (D.what₂.ft0 ⟨0, hD0⟩)) = 0 := by omega
    have h := (h3 labT hl (lab (D.what₂.ft0 ⟨0, hD0⟩)) (hg _)).2
    rw [hz', Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hnb] at h
    have : C * frg D * nbar D ≤ 1 / 3 * nbar D := mul_le_mul_of_nonneg_right hδ hnb.le
    linarith
  have hr : 0 < D.what₂.nRows (D.what₂.ft0 ⟨0, hD0⟩) := by
    rw [hs]
    exact Nat.mul_pos hn (hm _)
  unfold Rows.Data.nRows at hr
  obtain ⟨⟨σ, -⟩⟩ := Fintype.card_pos_iff.1 hr
  exact lt_of_le_of_lt (Nat.zero_le _) σ.2
end Formalism.MainNotions.PrimeDegreeVariant
