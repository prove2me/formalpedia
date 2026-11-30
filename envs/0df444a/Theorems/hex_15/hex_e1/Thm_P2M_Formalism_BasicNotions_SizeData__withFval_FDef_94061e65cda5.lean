-- Prove2me | Theorems.hex_15.hex_e1.Thm_P2M_Formalism_BasicNotions_SizeData__withFval_FDef_94061e65cda5
-- name    : P2M_Formalism_BasicNotions_SizeData__withFval_FDef_94061e65cda5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:40:18.044829+00:00
-- url     : https://prove2.me/theorems/15e131b2-a9b4-4690-aff2-151476634fa8
-- title:
--   P2 M Formalism Basic Notions Size Data  with Fval FDef 94061e65cda5: P2 M Formalism Basic Notions Size Data  with Fval FDef 94061e65cda5
-- statement:
--   The P2 M Formalism Basic Notions Size Data  with Fval FDef 94061e65cda5 construction uses the P2 M Formalism Basic Notions Size Data  with Fval FDef 94061e65cda5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L278-L280

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators

theorem P2M_Formalism_BasicNotions_SizeData__withFval_FDef_94061e65cda5 {D : D7} (L : SizeData₂ D) (hs : ∀ j w, w ∉ L.supp → Fval L j w = 0)
    (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L j w = 0) :
    (L.withFval hs hu).FDef := by sorry

alias «Formalism».«BasicNotions».«SizeData₂».«withFval_FDef» := P2M_Formalism_BasicNotions_SizeData__withFval_FDef_94061e65cda5
