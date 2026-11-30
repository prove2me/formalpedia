-- Prove2me | Theorems.hex_28.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:54:55.641082+00:00
-- url     : https://prove2.me/theorems/2887b43b-31fb-583b-b82d-8f80217254cd
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows sum w Row a6de94f5c7b3: P2 M Formalism Main Notions Bridge Lemma  rows sum w Row a6de94f5c7b3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows sum w Row a6de94f5c7b3 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows sum w Row a6de94f5c7b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L157-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L157-L167

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3 (S : Finset (D.s.Pair u u')) :
    ∑ p ∈ S, X.wRow p =
      ∑ Λ ∈ Y.what₂, wRow D Y.F0 Λ * ((S.filter (fun p => X.abelian₂ (D.s.pfst p) = Λ)).card : ℕ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sum_wRow» := P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3
