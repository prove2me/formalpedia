-- Prove2me | solution 1 for PositivityTheory.KCo.exists_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:42.784544+00:00
-- url     : https://prove2.me/submissions/0a3dfcac-e551-4378-bb47-39f30769f421

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_LFun_valued_alg
import Theorems.hex_f6.hex_6e.Thm_PositivityTheory_KCo_exists_level
import Theorems.hex_c4.hex_70.Thm_PositivityTheory_KCo_valued_atFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Filter Topology
open Formalism.L2.Host (IsUnitAt atFin)
open Neutral.B1 (Ideles localIdele)
open scoped Pointwise TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {w : HeightOneSpectrum (𝓞 E)} (f : (w.adicCompletion E)ˣ →* ℂˣ) (hf : Continuous fun x => (f x : ℂ))
    (π : 𝓞 E) (x : Eˣ) (hx : (x : E) = π) (h : π ∉ w.asIdeal) : ∃ N : ℕ, 0 < N ∧ f (atFin w x) ^ N = 1 := by
  obtain ⟨n, hn⟩ := exists_level f hf
  have hu : w.valuation E (π : E) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 h
  haveI : Finite (𝓞 E ⧸ w.asIdeal ^ n) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ w.ne_bot)
  have key : ∀ i j : ℕ, i < j → Ideal.Quotient.mk (w.asIdeal ^ n) (π ^ i) = Ideal.Quotient.mk _ (π ^ j) →
      ∃ N : ℕ, 0 < N ∧ f (atFin w x) ^ N = 1 := fun i j hij e => by
    refine ⟨j - i, by omega, ?_⟩
    rw [← map_pow, ← map_pow]
    refine hn _ (by rw [IsUnitAt, valued_atFin, Units.val_pow_eq_pow_val, map_pow, hx, hu, one_pow]) ?_
    have h1 : π ^ i * (π ^ (j - i) - 1) ∈ w.asIdeal ^ n := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
      exact Ideal.Quotient.eq.1 e.symm
    have h2 : w.valuation E ((π ^ i * (π ^ (j - i) - 1) : 𝓞 E) : E) ≤ WithZero.exp (-(n : ℤ)) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).2 h1
    have h3 : ((atFin w (x ^ (j - i)) : (w.adicCompletion E)ˣ) : w.adicCompletion E) - 1 =
        algebraMap E _ ((π : E) ^ (j - i) - 1) := by
      rw [map_sub, map_one, ← hx, ← Units.val_pow_eq_pow_val]; rfl
    rw [h3, valued_alg]
    simpa [hu] using h2
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => Ideal.Quotient.mk (w.asIdeal ^ n) (π ^ k)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h e
  · exact key j i h e.symm
