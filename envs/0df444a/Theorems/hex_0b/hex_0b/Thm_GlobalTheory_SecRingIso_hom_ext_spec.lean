-- Prove2me | Theorems.hex_0b.hex_0b.Thm_GlobalTheory_SecRingIso_hom_ext_spec
-- name    : GlobalTheory.SecRingIso.hom_ext_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:33:48.388949+00:00
-- url     : https://prove2.me/theorems/0b0b185d-9d6c-4965-a945-cb6ea71d6440
-- title:
--   Sec Ring Iso: hom ext spec
-- statement:
--   The Sec Ring Iso construction uses the hom ext spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L40-L45

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}

theorem GlobalTheory.SecRingIso.hom_ext_spec {A : CommRingCat.{0}} {p q : Z ⟶ Spec A}
    (h : ∀ (a : A) (z : Z), gs (𝟙 Z) z ⊤ (p.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a)) =
      gs (𝟙 Z) z ⊤ (q.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a))) : p = q := by sorry
