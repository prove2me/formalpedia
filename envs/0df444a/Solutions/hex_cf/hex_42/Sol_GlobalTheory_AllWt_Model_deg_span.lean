-- Prove2me | solution 1 for GlobalTheory.AllWt.Model.deg_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:51:10.001637+00:00
-- url     : https://prove2.me/submissions/858a5df0-8e05-4828-984a-5d491737e5f8

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt GlobalTheory.AllWt.Model
open NumberField IsDedekindDomain MeasureTheory Module
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [StarRing K]
namespace GlobalTheory.AllWt.Model
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {X : InfinitePlace K → Matrix ι ι ℂ}
    {N : (K →+* ℂ) → V → ℝ} (h : IsGram b X N) {j : ℕ} (hj : 0 < j) (e : Fin j → V) (he : LinearIndependent K e) :
    deg N (Submodule.span (𝓞 K) (Set.range e)) =
      -(1 / (2 * (Formalism.HN.nPl K : ℝ))) * Real.log (∏ v, (Formalism.HN.gramPl b X v e).det.re) := by
  have hX : ∀ v, IsUnit (X v).det := fun v => (h v).1
  have hL : (Submodule.span (𝓞 K) (Set.range e)).FG := Submodule.fg_span (Set.finite_range e)
  have hne : Submodule.span (𝓞 K) (Set.range e) ≠ ⊥ := fun h0 => by
    have : e ⟨0, hj⟩ ∈ Submodule.span (𝓞 K) (Set.range e) := Submodule.subset_span ⟨_, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact he.ne_zero _ this
  have hrk : Formalism.HN.rkK (Submodule.span (𝓞 K) (Set.range e)) = j := by
    rw [Formalism.HN.rkK, Submodule.span_span_of_tower, finrank_span_eq_card he, Fintype.card_fin]
  have h1 := (Formalism.HN.sizeMu K V ι b X hX _ hL hne).2.1
  have h2 := (Formalism.HN.htGram K V ι b X hX j e he).1
  have h3 := (Formalism.HN.plLat K V ι b X hX _ hL).2.2
  have hf : (0 : ℝ) < Formalism.HN.nPl K := by
    unfold Formalism.HN.nPl; exact_mod_cast Fintype.card_pos
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [deg, slope, slope_sq_eq h hL, h1, Formalism.HN.size, Real.log_rpow h3, h2, hrk]
  field_simp
end GlobalTheory.AllWt.Model
