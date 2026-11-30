-- Prove2me | solution 1 for GlobalTheory.limsupExt_upperSemicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:18:50.001808+00:00
-- url     : https://prove2.me/submissions/c914f988-4ce7-4fbb-87db-43a6ea29e273

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ac.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperSemicontinuousLimsupExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (Y : Type) [TopologicalSpace Y] (S : Set Y) (u : Y → ℝ) :
    UpperSemicontinuous (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u) := by
  intro y b hb
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have hev : ∀ᶠ y' in 𝓝[S] y, (u y' : EReal) < c :=
    Filter.eventually_lt_of_limsup_lt hc
  obtain ⟨O, hOy, hO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨O', hO'O, hO'open, hyO'⟩ := mem_nhds_iff.mp hOy
  filter_upwards [hO'open.mem_nhds hyO'] with y'' hy''
  have h2 : ∀ᶠ y' in 𝓝[S] y'', (u y' : EReal) ≤ c := by
    have : S ∩ O ∈ 𝓝[S] y'' :=
      inter_mem_nhdsWithin S (mem_of_superset (hO'open.mem_nhds hy'') hO'O)
    filter_upwards [this] with z hz using (hO ⟨hz.2, hz.1⟩).le
  have : GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u y'' ≤ c := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt
    exact Filter.limsup_le_of_le (by isBoundedDefault) h2
  exact lt_of_le_of_lt this hcb
end GlobalTheory
