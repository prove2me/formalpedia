-- Prove2me | Theorems.hex_3a.hex_b6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_lam_eq_1bac237e7038
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_lam_eq_1bac237e7038
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:31.898844+00:00
-- url     : https://prove2.me/theorems/3ab6787e-8c19-52d8-9103-357a6ba60406
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows lam eq 1bac237e7038: P2 M Formalism Main Notions Bridge Lemma  rows lam eq 1bac237e7038
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows lam eq 1bac237e7038 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows lam eq 1bac237e7038 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L61-L69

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_lam_eq_1bac237e7038 (D : D7) (large₂ : SizeData₂ D) (c Ca C2 Ch : ℝ) (q : ℕ) (Z : GramM D) :
    rows_lam D large₂ c Ca C2 Ch q Z = (HHZ D large₂.sc.b c Z ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 *
      (rows_GamD D large₂ Ca C2 * sizeZ D large₂.sc.b Ch Z ^ (C2 * (D.R.m : ℝ) ^ 2 + C2 * (D.R.m : ℝ) ^ 4 * 2)) *
      sizeZ D large₂.sc.b Ch Z ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_lam_eq» := P2M_Formalism_MainNotions_BridgeLemma__rows_lam_eq_1bac237e7038
