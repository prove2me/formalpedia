-- Prove2me | Theorems.hex_1d.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeV_nonneg_48664b622801
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sizeV_nonneg_48664b622801
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:24:12.438244+00:00
-- url     : https://prove2.me/theorems/1da98b53-aca2-4d78-82a8-6e2785d0fa02
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows size V nonneg 48664b622801: P2 M Formalism Main Notions Bridge Lemma  rows size V nonneg 48664b622801
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows size V nonneg 48664b622801 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows size V nonneg 48664b622801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L320-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L320-L322

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sizeV_nonneg_48664b622801 (H : ℝ) {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) : 0 ≤ sizeV H z z' γ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sizeV_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_sizeV_nonneg_48664b622801
