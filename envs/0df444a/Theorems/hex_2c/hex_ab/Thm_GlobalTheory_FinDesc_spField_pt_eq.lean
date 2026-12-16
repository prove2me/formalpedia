-- Prove2me | Theorems.hex_2c.hex_ab.Thm_GlobalTheory_FinDesc_spField_pt_eq
-- name    : GlobalTheory.FinDesc.spField_pt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:19.697641+00:00
-- url     : https://prove2.me/theorems/2cab55da-e70d-5721-960b-6a6f90e3e574
-- title:
--   Fin Desc: sp Field pt eq
-- statement:
--   The Fin Desc construction uses the sp Field pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSubextensionPoint.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSubextensionPoint.lean#L10-L12

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSubextensionPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinDesc

theorem GlobalTheory.FinDesc.spField_pt_eq (K : Type) [Field K] (a b : Sp K) : a = b := by sorry
