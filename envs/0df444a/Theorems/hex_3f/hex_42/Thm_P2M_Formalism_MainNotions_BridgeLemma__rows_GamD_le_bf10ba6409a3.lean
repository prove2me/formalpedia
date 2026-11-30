-- Prove2me | Theorems.hex_3f.hex_42.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_le_bf10ba6409a3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_le_bf10ba6409a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:28:50.762371+00:00
-- url     : https://prove2.me/theorems/3f42737f-8006-5499-9ade-2ff361d3a7e8
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Gam D le bf10ba6409a3: P2 M Formalism Main Notions Bridge Lemma  rows Gam D le bf10ba6409a3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Gam D le bf10ba6409a3 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Gam D le bf10ba6409a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDegF.lean#L15-L42

import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_le_bf10ba6409a3 (D : D7) (large₂ : SizeData₂ D) {Ca C2 C : ℝ} (hC2 : 2 * C2 ≤ C) (hCa : |Ca| ≤ C) :
    rows_GamD D large₂ Ca C2 ≤ GamS D large₂ * Real.exp (C * (D.R.m : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) *
      (C / D.R.k) ^ (D.R.k * D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_GamD_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_le_bf10ba6409a3
