-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__corank_one_bound_of_fibres_14e60f388cd2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:52:51.893733+00:00
-- url     : https://prove2.me/submissions/a370cb31-9738-4687-8cd1-ffc02b10ef51

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Theorems.hex_67.hex_ac.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_first_half_60e6dbf09c3c
import Theorems.hex_74.hex_3d.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_second_half_10b315dfb635
import Theorems.hex_9a.hex_81.Thm_P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d
import Theorems.hex_7c.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_rowBound_relevant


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
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c)
    (hF : rowsSingleFibre X Y) (hF' : wordPairTermSingleFibre X Y) (h7 : VanishingOnXAndXPlus.adm7 D large₂ C' Cl Cg cb Cu cT CT C0)
    (hδ2 : δ ≤ 1 / 2) (hδm0 : 0 ≤ δm) (hδm : δm ≤ 1 / 4) (hCa : 0 ≤ Ca) (hCak : (max Ca 1) ^ 3 ≤ D.R.k)
    (hq1 : 12 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 + |C2 * (D.R.m : ℝ) ^ 4| +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1)) :
    RowBound X Y clsOne (corankOneBound D large₂ u u' c C2 Ch δ C0) := by
  refine rowBound_relevant Y (fun p hp => ⟨hp.1, hp.2.1⟩) ?_
  intro S hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => IsSmallTerm Y (D.s.pfst p))]
  have a1 := corank_one_first_half Y h hSW hC4 hF hF' h7 hδ2 hδm0 hδm hCa hCak hq1
    (S.filter (fun p => IsSmallTerm Y (D.s.pfst p))) fun p hp =>
      ⟨hS p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
  have a2 := corank_one_second_half Y h hSW hC4 hF hF' h7 hδ2 hδm0 hδm hCa hCak hq1
    (S.filter (fun p => ¬ IsSmallTerm Y (D.s.pfst p))) fun p hp => by
      have hp1 := hS p (Finset.mem_filter.1 hp).1
      refine ⟨hp1, ?_⟩
      rcases small_term_of_corank_one_pair Y h.hH p hp1.1 hp1.2.1 hp1.2.2 with h' | h'
      · exact absurd h' (Finset.mem_filter.1 hp).2
      · exact h'
  unfold corankOneBound
  linarith
end Formalism.MainNotions.BridgeLemma₂
