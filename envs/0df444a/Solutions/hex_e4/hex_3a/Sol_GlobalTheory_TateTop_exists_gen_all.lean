-- Prove2me | solution 1 for GlobalTheory.TateTop.exists_gen_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:57:38.535851+00:00
-- url     : https://prove2.me/submissions/1a9e185b-f4b4-4c0a-a6da-42da6327b3fb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_TateTop_Gen_mono
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_TateTop_Gen_step
import Theorems.hex_00.hex_80.Thm_GlobalTheory_TateTop_exists_lim
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
theorem _root_.solution [ContinuousMul G] (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (h : ∀ r, ∃ c, Gen χ (r + 1) c) : ∃ c, ∀ r, Gen χ r c := by
  have st : ∀ r (c : {c // Gen χ r c}), ∃ c' : {c // Gen χ (r + 1) c},
      ∀ p, (l : ℤ_[l]) ^ r ∣ c'.1 p - c.1 p := fun r c => by
    obtain ⟨c', hc'⟩ := h r
    obtain ⟨c'', h1, h2⟩ := c.2.step hχ hc'
    exact ⟨⟨c'', h1⟩, h2⟩
  choose T hT using st
  obtain ⟨c₀, hc₀⟩ := h 0
  let C : ∀ r, {c // Gen χ r c} := fun r => Nat.rec ⟨c₀, hc₀.mono⟩ T r
  have hC : ∀ p n, (l : ℤ_[l]) ^ n ∣ (C (n + 1)).1 p - (C n).1 p := fun p n => hT n (C n) p
  choose L hL using fun p => exists_lim (fun n => (C n).1 p) (hC p)
  exact ⟨L, fun r => (C r).2.congr fun p => hL p r⟩
end GlobalTheory.TateTop
