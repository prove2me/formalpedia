-- Prove2me | Theorems.hex_1b.hex_f5.Thm_P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927
-- name    : P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:52.012543+00:00
-- url     : https://prove2.me/theorems/1bf51e10-7bd3-5de5-b6ee-a63271718274
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  pair Count Exponent nonneg 115451367927: P2 M Formalism Main Notions Bridge Lemma  pair Count Exponent nonneg 115451367927
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  pair Count Exponent nonneg 115451367927 construction uses the P2 M Formalism Main Notions Bridge Lemma  pair Count Exponent nonneg 115451367927 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L109-L114

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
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

theorem P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927 (D : D7) {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : 0 ≤ pairCountExponent D c s := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«pairCountExponent_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927
