-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:02:37.017402+00:00
-- url     : https://prove2.me/submissions/0309742b-2bce-4948-a0e7-00c87f3a19c9

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Theorems.hex_84.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__relevant_of_good_gram_69636ca62cfe
import Theorems.hex_53.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__switchBound_nonneg_5eea11d690a3
import Theorems.hex_ee.hex_31.Thm_P2M_Formalism_MainNotions_BridgeLemma__fourthMomentBound_nonneg_c3433eabadb9
import Theorems.hex_a2.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_inv_c44b14a999b6
import Theorems.hex_fb.hex_25.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_term_439abeb07ed6
import Theorems.hex_ad.hex_16.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_countOne_76c13f18d586
import Theorems.hex_42.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f
import Theorems.hex_25.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_massRows_nonneg_a164b255232d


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
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c)
    (hF : rowsSingleFibre X Y) (hF' : wordPairTermSingleFibre X Y) (x y : GramM D) (hx : wordPairGramGood X u u' large₂ c x)
    (hy : wordPairGramGood X u u' large₂ c y) (S' : Finset (D.s.Pair u u'))
    (hS' : ∀ p ∈ S', clsOne p ∧ D.s.relevant (D.s.pfst p) ∧ D.s.relevant (D.s.psnd p) ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) x ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) y) :
    ∑ p ∈ S', X.wRow p ≤ massRows D Y.F0 Y.what₂ * twoLabelCount D large₂ u u' c x y := by
  unfold twoLabelCount
  rw [mul_min_of_nonneg _ _ (rows_massRows_nonneg Y)]
  refine le_min ?_ ?_
  · refine rows_countOne Y h.hH hSW hC4 hF x y (relevant_of_good_gram hx) (relevant_of_good_gram hy) (switchBound_nonneg Y h hx)
      (fourthMomentBound_nonneg D large₂ h.hc x y) S' fun p hp => ?_
    obtain ⟨⟨g1, g2, n1, n2, s, _⟩, r1, r2, e1, e2⟩ := hS' p hp
    exact ⟨g1, g2, n1, n2, s, e1, e2, rows_RelZ_term X _ g1 r1, (rows_HHZ_inv e1 _ _).symm⟩
  · refine rows_countOne' Y h.hH hSW hC4 hF' x y (relevant_of_good_gram hx) (relevant_of_good_gram hy) (switchBound_nonneg Y h hy)
      (fourthMomentBound_nonneg D large₂ h.hc y x) S' fun p hp => ?_
    obtain ⟨⟨g1, g2, n1, n2, s, _⟩, r1, r2, e1, e2⟩ := hS' p hp
    exact ⟨g1, g2, n1, n2, s, e1, e2, rows_RelZ_term X _ g2 r2, (rows_HHZ_inv e2 _ _).symm⟩
end Formalism.MainNotions.BridgeLemma₂
