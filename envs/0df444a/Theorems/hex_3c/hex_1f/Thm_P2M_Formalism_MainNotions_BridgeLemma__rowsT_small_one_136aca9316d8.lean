-- Prove2me | Theorems.hex_3c.hex_1f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_one_136aca9316d8
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_one_136aca9316d8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:25.263022+00:00
-- url     : https://prove2.me/theorems/3c1f9ed1-e038-5247-abe5-4b5b6ae71b59
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T small one 136aca9316d8: P2 M Formalism Main Notions Bridge Lemma  rows T small one 136aca9316d8
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T small one 136aca9316d8 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T small one 136aca9316d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L839-L893
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L839-L893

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_one_136aca9316d8 {ι : Type*} [Fintype ι] (s : ι → ℝ) (T T' g : ℝ) (hT : 0 < T) (hT' : 0 < T') (hg : 0 < g)
    (hs : ∀ v, 0 < s v) (h : Real.sqrt (T * T' / g ^ 2) ^ Fintype.card ι ≤ ∏ v, 1 / s v) :
    ∏ v, min (T' * s v ^ 2) T' ≤ (4 * Real.sqrt (T' / T) * g) ^ Fintype.card ι := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_small_one» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_one_136aca9316d8
