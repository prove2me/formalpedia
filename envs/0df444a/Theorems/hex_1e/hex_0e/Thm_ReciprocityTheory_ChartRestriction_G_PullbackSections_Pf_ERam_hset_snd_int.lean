-- Prove2me | Theorems.hex_1e.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_hset_snd_int
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.ERam.hset_snd_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:37:32.989932+00:00
-- url     : https://prove2.me/theorems/1e0ed815-3759-58ff-b286-a95bd4576f81
-- title:
--   ERam: hset snd int
-- statement:
--   The ERam construction uses the hset snd int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/EigRamLift.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/EigRamLift.lean#L63-L72

import Definitions.hex_af.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamCore
import Definitions.hex_f9.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_GermSC
import Definitions.hex_79.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamLift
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.ERam
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {k : Type} [Field k] [Algebra ℚ k] [Algebra R k]

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.ERam.hset_snd_int {h : PS k 2 d} {X : Fin d → k} (hX : ((0 : Fin d → k), X) ∈ Hset (R := R) k h) (_hinj : Function.Injective (algebraMap R k)) :
    ∀ i, X i ∈ (algebraMap R k).range := by sorry
