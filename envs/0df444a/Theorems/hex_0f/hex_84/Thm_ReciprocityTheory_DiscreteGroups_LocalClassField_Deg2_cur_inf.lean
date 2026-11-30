-- Prove2me | Theorems.hex_0f.hex_84.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Deg2_cur_inf
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2.cur_inf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:43:05.509892+00:00
-- url     : https://prove2.me/theorems/0f843cd7-4eeb-4a88-a9ee-bbc3f6a16643
-- title:
--   Deg2: cur inf
-- statement:
--   The Deg2 construction uses the cur inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/HomFInjective.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/HomFInjective.lean#L28-L35

import Mathlib
import Definitions.hex_d8.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CurriedCoboundaryEq
import Definitions.hex_83.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HomFInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2
open ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationRestrictionInvariants ReciprocityTheory.Gal Cx Function
noncomputable section
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep R G) (N : Subgroup G) [N.Normal] (Q : TRep R (G ⧸ N)) (P : Pair Q M)

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2.cur_inf (hP : IsInvRep M N Q P) (z : Q.coch.X 2) (g h : G) :
    cur M (P.hom.f 2 z) g h = P.u (cur Q z (g : G ⧸ N) (h : G ⧸ N)) := by sorry
