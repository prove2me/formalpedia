-- Prove2me | Theorems.hex_22.hex_a8.Thm_GroundTheory_Global_Elliptic_vcPoint_scaleVC_toPoint
-- name    : GroundTheory.Global.Elliptic.vcPoint_scaleVC_toPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:32.803552+00:00
-- url     : https://prove2.me/theorems/22a876b2-a3e9-54d5-96dc-f92b145fa5cf
-- title:
--   Elliptic: vc Point scale VC to Point
-- statement:
--   The Elliptic construction uses the vc Point scale VC to Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L269-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L269-L282

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {c : ℂ}

theorem GroundTheory.Global.Elliptic.vcPoint_scaleVC_toPoint (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice)
    (z : ℂ) : vcPoint (scaleVC hc) (scaleVC_smul hc h) (toPoint L z) = toPoint L' (c * z) := by sorry
