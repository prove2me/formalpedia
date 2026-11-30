-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_pos_436500dd4bb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:19:39.149233+00:00
-- url     : https://prove2.me/submissions/0a92e3db-f105-4fbc-b591-c30fd59bd2d6

import Definitions.hex_71.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFibres
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Theorems.hex_b3.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_gg_eq_3bf95d2276bb
import Theorems.hex_c3.hex_23.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_pos_c9e4638eaf3d
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_8e.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125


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
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 c : ℝ} (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hT : TermPtsTie X Y)
    {Z : GramM D} (hZ : wordPairGramGood X u u' large₂ c Z) : 0 < wordPairGramProduct D u u' Z := by
  obtain ⟨t, hG, hrel, hE, _⟩ := hZ
  rw [gramProductG0_equiv_invariant hE]
  unfold wordPairGramProduct
  have hg : 0 < (gS D : ℝ) := by rw [← rows_gg_eq]; linarith [two_le_gg_of_count_hypotheses hH]
  exact mul_pos (Finset.prod_pos fun τ _ => rows_Gz_pos Y hT (d_rdE_pos hH) t hG hrel τ) (by positivity)
end Formalism.MainNotions.BridgeLemma₂
