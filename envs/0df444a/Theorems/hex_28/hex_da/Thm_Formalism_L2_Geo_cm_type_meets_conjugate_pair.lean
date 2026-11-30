-- Prove2me | Theorems.hex_28.hex_da.Thm_Formalism_L2_Geo_cm_type_meets_conjugate_pair
-- name    : Formalism.L2.Geo.cm_type_meets_conjugate_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:19:56.653808+00:00
-- url     : https://prove2.me/theorems/28da5b6f-796a-5b6f-88df-0ba87b034bb1
-- title:
--   Geo: cm type meets conjugate pair
-- statement:
--   The Geo construction uses the cm type meets conjugate pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L35-L45

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.Geo

theorem Formalism.L2.Geo.cm_type_meets_conjugate_pair {D : D7} (p : ℕ) [Fact p.Prime] (jc : DV.KW p →+* ℂ) (τ : DV.Emb D p) :
    τ ∈ DV.PsiOf D jc ↔ DV.cEmb D τ ∉ DV.PsiOf D jc := by sorry
