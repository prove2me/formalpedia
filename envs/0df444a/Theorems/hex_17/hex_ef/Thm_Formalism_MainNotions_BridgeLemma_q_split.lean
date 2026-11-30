-- Prove2me | Theorems.hex_17.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_q_split
-- name    : Formalism.MainNotions.BridgeLemma.q_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:37.048736+00:00
-- url     : https://prove2.me/theorems/17efb522-8fb3-521e-9687-7b548dba5acb
-- title:
--   Bridge Lemma: q split
-- statement:
--   The Bridge Lemma construction uses the q split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L180-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L180-L221

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}

theorem Formalism.MainNotions.BridgeLemma.q_split (hH : FrobeniusProjectedBounds.Hyp D large₂ C' Cl Cg cb Cu cT CT C0) (h1 : FrobeniusProjectedBounds.adm1 D large₂ C' Cl Cg cb Cu cT CT C0)
    (ha : FrobeniusProjectedBounds.Conclusion1 D large₂ X C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word) :
    Kmat D.s u u - FrobeniusProjectedBounds.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u) =
      KOf D.s u u (famNG D.s) + KOf D.s u u (famG D.s) := by sorry
