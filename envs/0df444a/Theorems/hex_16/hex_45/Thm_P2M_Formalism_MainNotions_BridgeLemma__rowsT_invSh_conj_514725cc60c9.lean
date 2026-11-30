-- Prove2me | Theorems.hex_16.hex_45.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_conj_514725cc60c9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_conj_514725cc60c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:23.383847+00:00
-- url     : https://prove2.me/theorems/16459ff4-405f-5067-a592-a269a47c7b88
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh conj 514725cc60c9: P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh conj 514725cc60c9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh conj 514725cc60c9 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh conj 514725cc60c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L820-L822
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L820-L822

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
open NumberField
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_conj_514725cc60c9 (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : invSh T T' F F' (ComplexEmbedding.conjugate φ) = invSh T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_invSh_conj» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_conj_514725cc60c9
