-- Prove2me | Theorems.hex_15.hex_73.Thm_GroundTheory_Arith_SchemeCoh_coimCokSC_shortExact
-- name    : GroundTheory.Arith.SchemeCoh.coimCokSC_shortExact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:17:54.006302+00:00
-- url     : https://prove2.me/theorems/1573abda-8df0-569b-be75-4d07f3edad8e
-- title:
--   Scheme Coh: coim Cok SC short Exact
-- statement:
--   The Scheme Coh construction uses the coim Cok SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L151-L153

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {C : Type*} [Category C] [Abelian C] {P Q : C} (α : P ⟶ Q)

theorem GroundTheory.Arith.SchemeCoh.coimCokSC_shortExact : (coimCokSC α).ShortExact := by sorry
