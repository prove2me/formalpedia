-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Deg_record_0f649d2a849b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:44:41.196205+00:00
-- url     : https://prove2.me/submissions/24784de5-5409-442b-b0da-ebb448b2d600

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_3c.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616
import Theorems.hex_c9.hex_7b.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_deg_count_ffbe0dc99810
import Theorems.hex_4b.hex_ff.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_deg_prod_f6ebeb5f492a
import Theorems.hex_ec.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RD_nonneg_9a52d8a418cb
import Theorems.hex_1c.hex_10.Thm_Formalism_MainNotions_BridgeLemma_aT_nonneg
import Theorems.hex_7c.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_rowBound_relevant
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4e.hex_89.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Zr_spec_642ea893f120
import Theorems.hex_25.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_massRows_nonneg_a164b255232d
import Theorems.hex_4d.hex_d5.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_50.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1
import Theorems.hex_5b.hex_50.Thm_P2M_Formalism_MainNotions_BridgeLemma__weighted_sum_le__b61ab611a494


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (hK : rows_KBound Y c)
    (hc1 : 1 ≤ c) (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ D.R.k)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) +
      (C2 * (D.R.m : ℝ) ^ 2 + C2 * (D.R.m : ℝ) ^ 4 * 2) / 2 + 12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1)) :
    RowBound X Y (clsDeg X s) (rows_degB D large₂ u c Ca C2 Ch s) := by
  refine rowBound_relevant Y (fun p hp => ⟨hp.1, hp.2.1⟩) ?_
  intro S hS
  have sp1 : ∀ p ∈ S, ZEquiv (termGramMatrix X (D.s.pfst p)) (termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p)) ∧
      wordPairGramGood X u u' large₂ c (termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p)) := fun p hp =>
    rows_Zr_spec Y h.hH h.hHH _ (hS p hp).1.1 (hS p hp).2.1
  have sp2 : ∀ p ∈ S, ZEquiv (termGramMatrix X (D.s.psnd p)) (termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) ∧
      wordPairGramGood X u u' large₂ c (termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) := fun p hp =>
    rows_Zr_spec Y h.hH h.hHH _ (hS p hp).1.2.1 (hS p hp).2.2
  have key := weighted_sum_le' S (fun p => X.wRow p) (fun p => aT X (D.s.pfst p) / Real.sqrt (dimPi (hc := D.hcW) u))
    (fun p => aT X (D.s.psnd p) / Real.sqrt (dimPi (hc := D.hcW) u)) (fun p => termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p))
    (fun p => termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) (massRows D Y.F0 Y.what₂) (rows_RD D large₂ u c Ca C2 Ch s)
    (rows_Phi D large₂ c Ch) (fun x y => wordSublatticeTripleBound D large₂ u c x y s (rows_DeD D u u' s x y))
    (rows_alD D large₂ u u' c Ca C2 Ch q) (fun Z => sizeZ D large₂.sc.b Ch Z ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)))
    (rows_massRows_nonneg Y) (rows_RD_nonneg Y h s)
    (fun p _ => (X.wRow_pos p).le) (fun p _ => div_nonneg (aT_nonneg _ _) (Real.sqrt_nonneg _))
    (fun p _ => div_nonneg (aT_nonneg _ _) (Real.sqrt_nonneg _))
    (fun p hp => rows_deg_term Y h _ (hS p hp).1.1 (hS p hp).2.1)
    (fun p hp => rows_deg_term Y h _ (hS p hp).1.2.1 (hS p hp).2.2)
    (by
      rintro x y ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩ S' hS' hl
      refine rows_deg_count Y h hK hc1 s hs hsk _ _ (sp1 p1 hp1).2 (sp2 p2 hp2).2 S' fun p hp => ?_
      refine ⟨(hS p (hS' hp)).1, ?_, ?_⟩
      · rw [← (hl p hp).1]; exact (sp1 p (hS' hp)).1
      · rw [← (hl p hp).2]; exact (sp2 p (hS' hp)).1)
    (by
      rintro x y ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩
      exact rows_deg_prod Y h s hs hq2 _ _ (sp1 p1 hp1).2 (sp2 p2 hp2).2)
    (fun x => Real.sqrt_nonneg _)
    (fun x => Real.rpow_nonneg (le_trans zero_le_one (rows_one_le_sizeZ _ _ _)) _)
    (fun 𝒵 h𝒵 => rows_nd_size Y h 𝒵 fun Z hZ => by obtain ⟨p, hp, rfl⟩ := h𝒵 Z hZ; exact (sp1 p hp).2)
    (fun 𝒵 h𝒵 => rows_nd_size Y h 𝒵 fun Z hZ => by obtain ⟨p, hp, rfl⟩ := h𝒵 Z hZ; exact (sp2 p hp).2)
  rw [rows_wP_sum h.hdim S]
  calc dimPi (hc := D.hcW) u * _
      ≤ dimPi (hc := D.hcW) u * (massRows D Y.F0 Y.what₂ * (rows_RD D large₂ u c Ca C2 Ch s * rows_Phi D large₂ c Ch ^ 2)) :=
        mul_le_mul_of_nonneg_left key h.hdim.le
    _ = massRows D Y.F0 Y.what₂ * dimPi (hc := D.hcW) u * rows_degB D large₂ u c Ca C2 Ch s := by
        unfold rows_degB; ring
end Formalism.MainNotions.BridgeLemma₂
