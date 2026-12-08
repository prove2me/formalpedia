-- Prove2me | solution 1 for DynPrincipalAgent.HJB.ito_filtration_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:35:24.09115+00:00
-- url     : https://prove2.me/submissions/3585fc34-5fec-4524-84a2-aed92995db6e

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q23

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `B^t_k` is `𝓕^t_i`-measurable for `k ≤ i`. -/
lemma shiftB_meas (S : Setting Ω) (t : ℝ≥0) {k i : ℝ≥0} (hki : k ≤ i) :
    Measurable[S.filt t i] (S.shiftB t k) := by
  have h := (Filtration.stronglyAdapted_natural
    (u := S.shiftB t) (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) k)
  exact (h.mono ((S.filt t).mono hki)).measurable

/-- **Nested shifted filtrations.** For `t ≤ t'`, `𝓕^{t'}_s ⊆ 𝓕^t_s` for every `s`. -/
theorem filt_anti (S : Setting Ω) {t t' : ℝ≥0} (htt' : t ≤ t') (s : ℝ≥0) :
    S.filt t' s ≤ S.filt t s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t' j) _) ≤ S.filt t s
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t' ≤ s
  · have heq : S.shiftB t' j = fun ω => S.shiftB t (max j t') ω - S.shiftB t t' ω := by
      funext ω
      simp only [Setting.shiftB, max_eq_left (le_max_of_le_right htt' : t ≤ max j t'),
        max_eq_left htt']
      ring
    rw [heq]
    exact (shiftB_meas S t (max_le hj hts)).sub (shiftB_meas S t hts)
  · have heq : S.shiftB t' j = fun _ => 0 := by
      funext ω
      simp only [Setting.shiftB]
      rw [max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))]
      ring
    rw [heq]; exact measurable_const

/-- **Itô integrals and larger filtrations.** If `J` is the Itô integral of `H` for a filtration `𝓕`,
it is also the Itô integral of `H` for every larger filtration `𝓖 ≥ 𝓕`. -/
theorem ito_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hprog, hsq⟩, hadapt, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨fun i => (hprog i).mono ?_, hsq⟩, fun i => (hadapt i).mono (h𝓕𝓖 i), ?_⟩
  · exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h𝓕𝓖 i))
  · let Gs : ℕ → SimpleIntegrand 𝓖 P T := fun m =>
      { r := (Hs m).r, t := (Hs m).t, mono := (Hs m).mono, start := (Hs m).start,
        finish := (Hs m).finish, ξ := (Hs m).ξ,
        meas := fun i => ((Hs m).meas i).mono (h𝓕𝓖 _), sq := (Hs m).sq }
    exact ⟨Gs, hconv, hconvJ⟩

end Q23
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J :=
  DynPrincipalAgent.HJB.Q23.ito_mono h𝓕𝓖 hJ
