-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:27.143111+00:00
-- url     : https://prove2.me/submissions/630e94d7-0ec0-4e1a-a8e4-55c7b5ff511f

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_2c.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_gauge_iff
import Theorems.hex_0b.hex_2e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_val_eq
import Theorems.hex_24.hex_52.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_harmonic_iff
import Theorems.hex_67.hex_84.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_eigen_eq
import Theorems.hex_77.hex_47.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_indep_span_iff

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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)]
    (k : Type) [Field k] [CharZero k] (R : Type) [CommRing R] [Algebra R k] (d : ℕ) (B : FB R d (𝓞 E))
    (w0 : 𝓞 E) (r : (E →+* k) → ℕ) :
    (∀ (u : (Σ τ : E →+* k, Fin (r τ)) → Fin d → k),
      (∀ τ : E →+* k, LinearIndependent k (fun i : Fin (r τ) => u ⟨τ, i⟩) ∧
        Submodule.span k (Set.range fun i : Fin (r τ) => u ⟨τ, i⟩) = BalancedFrameGauge.lieEigen k B τ) →
      ∀ (n N : ℕ) (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k), BalancedFrameGauge.IsHarmonic r P →
      ∀ (h h' : PS k 2 d), B.IsCanonGauge k h → BalancedFrameGauge.IsBalancedGauge k B h' →
      ∀ f : PS k n d, BalancedFrameGauge.valCols k B h w0 N f u P = BalancedFrameGauge.valCols k B h' w0 N f u P) ↔
    (∀ (u : ∀ τ : E →+* k, Module.Basis (Fin (r τ)) k (BiadditiveBalancedSeries.lieEig B τ))
      (n N : ℕ) (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k),
      BiadditiveBalancedSeries.IsHarmonic r P →
      ∀ (f : PS k n d) (hc g : PS k 2 d), B.IsCanonGauge k hc → BiadditiveBalancedSeries.IsBiaddBalanced B k g →
        BiadditiveBalancedSeries.frameVal B k g w0 N f (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P =
          BiadditiveBalancedSeries.frameVal B k hc w0 N f
            (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P) := by
  constructor
  · intro H u n N P hP f hc g hhc hg
    rw [← val_eq k B hg.ax0, ← val_eq k B hhc.ax0]
    refine (H _ (fun τ => ?_) n N P ((harmonic_iff r P).2 hP) hc g hhc ((gauge_iff k B g).2 hg) f).symm
    rw [eigen_eq]
    exact (indep_span_iff _ _).2 ⟨u τ, fun _ => rfl⟩
  · intro H u hu n N P hP h h' hh hh' f
    choose b hb using fun τ : E →+* k =>
      (indep_span_iff (BiadditiveBalancedSeries.lieEig B τ) (fun i : Fin (r τ) => u ⟨τ, i⟩)).1 (hu τ)
    have e : u = fun l : Σ τ : E →+* k, Fin (r τ) => (b l.1 l.2 : Fin d → k) :=
      funext fun l => (hb l.1 l.2).symm
    rw [val_eq k B hh.ax0, val_eq k B hh'.ax0, e]
    exact (H b n N P ((harmonic_iff r P).1 hP) f h h' hh ((gauge_iff k B h').1 hh')).symm
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
