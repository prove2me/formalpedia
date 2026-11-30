-- Prove2me | Theorems.hex_00.hex_e8.Thm_GroundTheory_Arith_Abelian_mem_E0_iff
-- name    : GroundTheory.Arith.Abelian.mem_E0_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:54.539861+00:00
-- url     : https://prove2.me/theorems/00e8610b-cf75-5812-bc7a-274420a47408
-- title:
--   Abelian: mem E0 iff
-- statement:
--   The Abelian construction uses the mem E0 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupReduction.lean#L757-L757
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupReduction.lean#L757-L757

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic]
variable [DecidableEq K] [DecidableEq (ResidueField 𝒪)]

theorem GroundTheory.Arith.Abelian.mem_E0_iff (P : (curveK K W).Point) : P ∈ E0 K W ↔ P ∈ E0Set K W := by sorry
