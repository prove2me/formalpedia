-- Prove2me | Theorems.hex_02.hex_1d.Thm_GlobalTheory_NatFun_spMap_id
-- name    : GlobalTheory.NatFun.spMap_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:20:49.850701+00:00
-- url     : https://prove2.me/theorems/021dd9f3-a337-46b2-bdb7-47ae941ea1ae
-- title:
--   Nat Fun: sp Map id
-- statement:
--   The Nat Fun construction uses the sp Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/HasChartsOfForallIsAffineOpen.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/HasChartsOfForallIsAffineOpen.lean#L62-L63

import Mathlib
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasChartsOfForallIsAffineOpen
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp)
open GlobalTheory GlobalTheory.NatFun
variable {k : Type} [CommRing k]
variable {X : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C]

theorem GlobalTheory.NatFun.spMap_id : spMap (AlgHom.id k A) = 𝟙 (sp (R₀ := k) A) := by sorry
