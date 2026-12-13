-- Prove2me | solution 1 for Erdos910.Rudin.Plane.eq_height
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:08.954049+00:00
-- url     : https://prove2.me/submissions/45ec29a4-c83b-48dd-96a5-fae64014438e

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_46.hex_8a.Thm_Erdos910_Rudin_Chains_approx_noInterval
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_c5.hex_a2.Thm_Erdos910_Rudin_split_preimage

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem InRun.good_left {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x :=
  h.imp And.left And.left

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

theorem Islice_noInterval {s : ℕ} {x y₁ y₂ : ℝ} (hx : Good (stages S₀ s).L (stages S₀ s).m x)
    (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ Islice S₀ s) : y₂ ≤ y₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (show (1 / 6 : ℝ) < 1 by norm_num)
  have := approx_noInterval S₀ d s x y₁ y₂ hx fun y hy => mem_iInter.1 (h y hy) d
  linarith

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem I_subset_image (t : ℕ) : Q.I ⊆ (stage t).φ '' rect (stage t).L := by
  rw [I_eq t]
  exact image_mono (Islice_subset_rect _ _)

theorem pre_subset_Islice {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    p ∈ Islice (base planeHomeomorph) (t + 1) := by
  have h := hXI hp.2
  rw [I_eq t] at h
  obtain ⟨p', hp', he⟩ := h
  rwa [(stage t).emb.inj (Islice_subset_rect _ _ hp') hp.1 he] at hp'

/-- `Xₜ` cannot be split by two closed sets. -/
theorem split_pre {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (t : ℕ) {A B : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : ∀ p ∈ pre X t, p ∈ A ∨ p ∈ B) (hdis : ∀ p ∈ pre X t, p ∈ A → p ∉ B) :
    (∀ p ∈ pre X t, p ∈ A) ∨ (∀ p ∈ pre X t, p ∈ B) := by
  have := split_preimage (isCompact_rect _) (stage t).emb.cont (stage t).emb.inj hXp hXc
    (hXI.trans (I_subset_image t)) hA hB (fun p hp hpX => hcov p ⟨hp, hpX⟩)
    (fun p hp hpX => hdis p ⟨hp, hpX⟩)
  exact this.imp (fun h p hp => h p hp.1 hp.2) (fun h p hp => h p hp.1 hp.2)

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) {p q : ℝ × ℝ} (hp : p ∈ pre X t)
    (hq : q ∈ pre X t) : p.2 = q.2 := by
  have key : ∀ p ∈ pre X t, ∀ q ∈ pre X t, ¬ p.2 < q.2 := by
    intro p hp q hq hlt
    -- a height between them with no point of `I` over the run
    obtain ⟨y₀, hy₀, hy₀S⟩ : ∃ y₀ ∈ Icc p.2 q.2,
        (p.1, y₀) ∉ Islice (base planeHomeomorph) (t + 1) := by
      by_contra hc
      push Not at hc
      have := Islice_noInterval _ (hrun _ (hsub p hp) _ (hsub p hp)).good_left hc
      linarith
    have hnone : ∀ r ∈ pre X t, r.2 ≠ y₀ := by
      intro r hr hry
      apply hy₀S
      have := Islice_indep _ (x := r.1) (y := r.2) (hrun _ (hsub r hr) _ (hsub p hp))
        (pre_subset_Islice hXI hr)
      rwa [hry] at this
    rcases split_pre hXc hXp hXI t (A := {r | r.2 ≤ y₀}) (B := {r | y₀ ≤ r.2})
        (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
        (fun r _ => le_total r.2 y₀)
        (fun r hr (h1 : r.2 ≤ y₀) (h2 : y₀ ≤ r.2) => hnone r hr (le_antisymm h1 h2)) with h | h
    · exact hnone q hq (le_antisymm (h q hq) hy₀.2)
    · exact hnone p hp (le_antisymm hy₀.1 (h p hp))
  exact le_antisymm (not_lt.1 (key q hq p hp)) (not_lt.1 (key p hp q hq))
