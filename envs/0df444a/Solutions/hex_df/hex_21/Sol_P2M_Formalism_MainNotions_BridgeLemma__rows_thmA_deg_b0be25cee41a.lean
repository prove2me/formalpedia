-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_deg_b0be25cee41a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:33.996173+00:00
-- url     : https://prove2.me/submissions/8fecd42d-b4a6-4921-9815-df6c457dafa6

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_7e.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
import Theorems.hex_62.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Kpair_eq_ab0c35ca5923
import Theorems.hex_b3.hex_99.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_gg_eq_3bf95d2276bb
import Theorems.hex_5a.hex_2d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee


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
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (hG0 : @LatticeDeterminantFactorization D X u u') (hrd : 0 < D.host.rdE)
    (p : D.s.Pair u u') (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p)
    (hnd : ¬ ndP X p) :
    pairDeterminant X p ≤ rows_DeD D u u' (D.s.s0 p) (termGramMatrix X (D.s.pfst p)) (termGramMatrix X (D.s.psnd p)) := by
  have h := ((rows_thmA Y hThA hSt p hG1 hG2 hs).2 hnd).2.2
  have e1 : G0 (X.abelian₂ (D.s.pfst p)) (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) =
      wordPairGramProduct D u u' (termGramMatrix X (D.s.pfst p)) := hG0 (D.s.pfst p) hG1
  have e2 : G0 (X.abelian₂ (D.s.psnd p)) (gS D) (X.fl (D.s.psnd p)) (X.fl' (D.s.psnd p)) =
      wordPairGramProduct D u u' (termGramMatrix X (D.s.psnd p)) := hG0 (D.s.psnd p) hG2
  rw [← X.pLam p, ← X.pfl p] at e2
  rw [e1, e2, ← X.s0_eq p, ← rows_gg_eq, rows_Kpair_eq Y hrd, rows_Kt_KZ Y hrd, rows_Kt_KZ Y hrd] at h
  unfold rows_DeD
  have e3 : (Tr D u)⁻¹ ^ D.R.f = (((Tu D u : ℕ) : ℝ) ^ D.R.f)⁻¹ := by rw [inv_pow]; rfl
  rw [e3]
  calc pairDeterminant X p ≤ _ := h
    _ = _ := by ring
end Formalism.MainNotions.BridgeLemma₂
