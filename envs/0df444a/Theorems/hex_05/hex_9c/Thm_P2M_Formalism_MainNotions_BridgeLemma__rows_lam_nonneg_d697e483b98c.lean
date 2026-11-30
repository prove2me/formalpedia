-- Prove2me | Theorems.hex_05.hex_9c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_lam_nonneg_d697e483b98c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_lam_nonneg_d697e483b98c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:56.418935+00:00
-- url     : https://prove2.me/theorems/059ccc4f-1e6d-5919-9b4a-6fbf0a0ad4fb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows lam nonneg d697e483b98c: P2 M Formalism Main Notions Bridge Lemma  rows lam nonneg d697e483b98c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows lam nonneg d697e483b98c construction uses the P2 M Formalism Main Notions Bridge Lemma  rows lam nonneg d697e483b98c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L71-L76

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_lam_nonneg_d697e483b98c (D : D7) (large₂ : SizeData₂ D) (c Ca C2 Ch : ℝ) (q : ℕ) (Z : GramM D) : 0 ≤ rows_lam D large₂ c Ca C2 Ch q Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_lam_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_lam_nonneg_d697e483b98c
