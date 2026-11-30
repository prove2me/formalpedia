-- Prove2me | Theorems.hex_42.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:06.802481+00:00
-- url     : https://prove2.me/theorems/4208ae06-7c53-5fad-a06a-42450078ea74
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows count One  5f503272937f: P2 M Formalism Main Notions Bridge Lemma  rows count One  5f503272937f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows count One  5f503272937f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows count One  5f503272937f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L336-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L336-L389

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f {C' Cl Cg cb Cu cT CT C0 A CSW C4 : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A CSW) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C4)
    (hF : wordPairTermSingleFibre X Y) (Z' Z'' : GramM D) (hZ' : RelZ D Z') (hZ'' : RelZ D Z'')
    (hB : 0 ≤ wordPairSwapBound D large₂ u u' CSW Z'') (hP : 0 ≤ gramPairQuadrupleBound D large₂ C4 Z'' Z') (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      D.s.generic (D.s.pfst p) ∧ D.s.generic (D.s.psnd p) ∧ D.s.s0 p = 1 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ RelZ D (termGramMatrix X (D.s.psnd p)) ∧
      HHZ D large₂.sc.b C4 (termGramMatrix X (D.s.psnd p)) = HHZ D large₂.sc.b C4 Z'') :
    ∑ p ∈ S, X.wRow p ≤ massRows D Y.F0 Y.what₂ * (wordPairSwapBound D large₂ u u' CSW Z'' * gramPairQuadrupleBound D large₂ C4 Z'' Z') := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_countOne'» := P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f
