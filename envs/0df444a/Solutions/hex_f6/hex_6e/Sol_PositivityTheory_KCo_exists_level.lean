-- Prove2me | solution 1 for PositivityTheory.KCo.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:00.946601+00:00
-- url     : https://prove2.me/submissions/d7ce2d10-8be3-4d26-8db6-69725646c3f7

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Theorems.hex_4f.hex_a1.Thm_GlobalTheory_CharConductor_eq_one_of_pow_near_one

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
theorem solution {w : HeightOneSpectrum (𝓞 E)} (f : (w.adicCompletion E)ˣ →* ℂˣ) (hf : Continuous fun x => (f x : ℂ)) :
    ∃ n : ℕ, ∀ x, IsUnitAt w x → Valued.v ((x : w.adicCompletion E) - 1) ≤ WithZero.exp (-(n : ℤ)) → f x = 1 := by
  have hc : Continuous fun a => ‖(f a : ℂ) - 1‖ := (hf.sub continuous_const).norm
  have h0 : {a : (w.adicCompletion E)ˣ | ‖(f a : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 1 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at h0
  obtain ⟨t, ht, hsub⟩ := h0
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp ht
  have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by simp
  refine ⟨(1 - WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)).toNat, fun x hx hx1 => ?_⟩
  refine Units.ext (GlobalTheory.CharConductor.eq_one_of_pow_near_one fun m => ?_)
  rw [← Units.val_pow_eq_pow_val, ← map_pow]
  apply hsub
  apply hγ
  simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_pow_eq_pow_val, Units.val_one]
  have hx' : Valued.v (x : w.adicCompletion E) = 1 := hx
  have h1 : Valued.v ((x : w.adicCompletion E) ^ m - 1) ≤ Valued.v ((x : w.adicCompletion E) - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (x : w.adicCompletion E) ^ (m + 1) - 1 = x ^ m * (x - 1) + (x ^ m - 1) := by ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ih
      rw [map_mul, map_pow, hx', one_pow, one_mul]
  refine (h1.trans hx1).trans_lt ?_
  conv_rhs => rw [← WithZero.exp_log hγ0]
  exact WithZero.exp_lt_exp.mpr (by omega)
