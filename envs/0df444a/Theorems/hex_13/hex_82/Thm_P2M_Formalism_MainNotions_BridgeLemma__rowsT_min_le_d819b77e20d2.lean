-- Prove2me | Theorems.hex_13.hex_82.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:25.204119+00:00
-- url     : https://prove2.me/theorems/13827212-cf37-5b65-8f8c-656341999064
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T min le d819b77e20d2: P2 M Formalism Main Notions Bridge Lemma  rows T min le d819b77e20d2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T min le d819b77e20d2 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T min le d819b77e20d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L1045-L1055
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L1045-L1055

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2 {ν T' t G κ K : ℝ} (hν : 0 < ν) (ht : 0 < t) (hG : 0 < G) (hκ : 0 < κ)
    (h1 : K ≤ G * (T' * t)) (h2 : 1 ≤ K * κ) : min 1 (ν * t * G * κ) ≤ min ν T' * t * G * κ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_min_le» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2
