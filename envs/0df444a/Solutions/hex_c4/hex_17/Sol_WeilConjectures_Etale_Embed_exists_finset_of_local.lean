-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.exists_finset_of_local
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:46.851119+00:00
-- url     : https://prove2.me/submissions/d60df5d8-365a-4f24-8b43-e70f546ba308

import Mathlib
import Definitions.hex_6e.hex_83.Def_WeilConjectures_Etale_NoetherianInductionPrimes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.exists_finset_of_local`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.Embed.exists_gt_of_minimalPrimes from Definitions.hex_6e.hex_83.Def_WeilConjectures_Etale_NoetherianInductionPrimes

namespace WeilConjectures.Etale.Embed
open private exists_gt_of_minimalPrimes from Definitions.hex_6e.hex_83.Def_WeilConjectures_Etale_NoetherianInductionPrimes

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {ι : Type*}

/-- A property holding near every point of a noetherian spectrum is covered by finitely many indices -/
theorem _root_.solution (P : ι → PrimeSpectrum A → Prop)
    (h : ∀ x : PrimeSpectrum A, ∃ i, ∃ f : A, f ∉ x.asIdeal ∧
      ∀ y : PrimeSpectrum A, x.asIdeal ≤ y.asIdeal → f ∉ y.asIdeal → P i y) :
    ∃ s : Finset ι, ∀ y : PrimeSpectrum A, ∃ i ∈ s, P i y := by
  classical
  suffices H : ∀ I : Ideal A, ∃ s : Finset ι, ∀ y : PrimeSpectrum A, I ≤ y.asIdeal →
      ∃ i ∈ s, P i y by
    obtain ⟨s, hs⟩ := H ⊥
    exact ⟨s, fun y ↦ hs y bot_le⟩
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
    by_cases hI : I = ⊤
    · refine ⟨∅, fun y hy ↦ ?_⟩
      exact absurd (top_le_iff.1 (hI ▸ hy)) y.isPrime.ne_top
    · obtain ⟨⟨𝔭, h𝔭⟩⟩ := Ideal.nonempty_minimalPrimes hI
      obtain ⟨i, f, hf, hP⟩ := h ⟨𝔭, h𝔭.1.1⟩
      obtain ⟨J, hIJ, hJ⟩ := exists_gt_of_minimalPrimes h𝔭 hf
      obtain ⟨s, hs⟩ := ih J hIJ
      refine ⟨insert i s, fun y hy ↦ ?_⟩
      by_cases hy' : 𝔭 ≤ y.asIdeal ∧ f ∉ y.asIdeal
      · exact ⟨i, Finset.mem_insert_self _ _, hP y hy'.1 hy'.2⟩
      · obtain ⟨j, hj, hPj⟩ := hs y (hJ y.asIdeal y.isPrime hy hy')
        exact ⟨j, Finset.mem_insert_of_mem hj, hPj⟩

end WeilConjectures.Etale.Embed

end
