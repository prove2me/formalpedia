-- Prove2me | solution 1 for GlobalTheory.SplitLinear.relIndex_matrix_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:11.869208+00:00
-- url     : https://prove2.me/submissions/e0585a76-38a4-4933-a6c3-dc5a2b2e2cbe

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_SplitLinear_absV_mul
import Theorems.hex_b8.hex_0a.Thm_GlobalTheory_SplitLinear_absV_pow
import Theorems.hex_db.hex_bb.Thm_GlobalTheory_SplitLinear_exists_mul_map
import Theorems.hex_ac.hex_02.Thm_GlobalTheory_SplitLinear_relIndex_comap_lattice
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_SplitUnif_card_residueField
import Theorems.hex_c0.hex_71.Thm_GlobalTheory_SplitUnif_irreducible_of_valued
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_SplitUnif_mem_max
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : ℕ) (M M' : AddSubgroup (Matrix (Fin b) (Fin a) (Fv F v))), (∀ o ∈ v.adicCompletionIntegers F, ∀ m ∈ M, (o : Fv F v) • m ∈ M) → (∃ N : ℕ, 0 < N ∧ ∀ m ∈ M, ∀ i j, (N : Fv F v) * m i j ∈ v.adicCompletionIntegers F) → (∀ w : Matrix (Fin b) (Fin a) (Fv F v), ∃ N : ℕ, 0 < N ∧ N • w ∈ M) → ∀ (H : Matrix (Fin b) (Fin b) (Fv F v)) (G : Matrix (Fin a) (Fin a) (Fv F v)) (x y : (Fv F v)ˣ), G.det = x → H.det = y → (∀ m ∈ M, H * m * G ∈ M) → (∀ w, w ∈ M' ↔ H * w * G ∈ M) → ((M.relIndex M' : ℕ) : ℝ) = (GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v x ^ b * GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v y ^ a)⁻¹ := by
  intro F _ _ v a b M M' hsm hbd hsp H G x y hG hH hst hM'
  have hq : ∀ n : ℕ, 0 < n → (n : Fv F v) ≠ 0 := by
    intro n hn
    rw [← map_natCast (algebraMap F (Fv F v)) n]
    exact (map_ne_zero (algebraMap F (Fv F v))).2 (Nat.cast_ne_zero.2 hn.ne')

  let MO : Submodule (v.adicCompletionIntegers F) (Matrix (Fin b) (Fin a) (Fv F v)) :=
    { toAddSubmonoid := M.toAddSubmonoid
      smul_mem' := fun c m hm => hsm c c.2 m hm }

  obtain ⟨N0, hN0, hbdN⟩ := hbd
  let φ : (Fin b → Fin a → v.adicCompletionIntegers F) →ₗ[v.adicCompletionIntegers F]
      Matrix (Fin b) (Fin a) (Fv F v) :=
    { toFun := fun c => Matrix.of fun i j => (N0 : Fv F v)⁻¹ * (c i j : Fv F v)
      map_add' := fun c d => by
        ext i j
        simp [mul_add]
      map_smul' := fun r c => by
        ext i j
        simp [Algebra.smul_def]
        ring }
  have hle : MO ≤ LinearMap.range φ := by
    intro m hm
    refine ⟨fun i j => ⟨(N0 : Fv F v) * m i j, hbdN m hm i j⟩, ?_⟩
    ext i j
    simp [φ, inv_mul_cancel_left₀ (hq N0 hN0)]
  have hfg : MO.FG := by
    have : IsNoetherian (v.adicCompletionIntegers F) MO := isNoetherian_of_le hle
    rw [← Module.Finite.iff_fg]
    infer_instance
  have htop : Submodule.span (Fv F v) (MO : Set (Matrix (Fin b) (Fin a) (Fv F v))) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨n, hn, hnw⟩ := hsp w
    have h1 : w = (n : Fv F v)⁻¹ • (n • w) := by
      rw [← Nat.cast_smul_eq_nsmul (Fv F v), inv_smul_smul₀ (hq n hn)]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hnw)
  have hlat : Submodule.IsLattice (Fv F v) MO := ⟨hfg, htop⟩

  obtain ⟨B, hBw, hBdet⟩ := exists_mul_map H G
  have hdetB : LinearMap.det B ≠ 0 := by
    rw [hBdet, hG, hH]
    exact mul_ne_zero (pow_ne_zero _ x.ne_zero) (pow_ne_zero _ y.ne_zero)
  have hBbij : Function.Bijective B := by
    obtain ⟨U, hU⟩ := (LinearMap.isUnit_iff_isUnit_det B).2 (Ne.isUnit hdetB)
    have h1 : ∀ w, U.inv (B w) = w := fun w => by
      rw [← hU]; exact LinearMap.congr_fun U.inv_val w
    have h2 : ∀ w, B (U.inv w) = w := fun w => by
      rw [← hU]; exact LinearMap.congr_fun U.val_inv w
    exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

  obtain ⟨π0, hπ0⟩ := v.valuation_exists_uniformizer' F
  set pK : Fv F v := algebraMap F (Fv F v) (π0 : F) with hpK
  have hpv : Valued.v pK = WithZero.exp (-1) := by
    have h1 : Valued.v pK = v.valuation F (π0 : F) := v.valuedAdicCompletion_eq_valuation' (π0 : F)
    rw [h1]
    exact hπ0
  have hpmem : pK ∈ v.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hpv]
    exact le_of_lt (by decide)
  set p : v.adicCompletionIntegers F := ⟨pK, hpmem⟩ with hp_def
  have hirr : Irreducible p := GlobalTheory.SplitUnif.irreducible_of_valued v p hpv
  have hpK0 : pK ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpv
    exact WithZero.zero_ne_coe hpv

  have hP : ∀ z : 𝓞 F, z ∈ v.asIdeal ↔ Valued.v (algebraMap F (Fv F v) (z : F)) < 1 := by
    intro z
    have h1 : Valued.v (algebraMap F (Fv F v) (z : F)) = v.valuation F (z : F) :=
      v.valuedAdicCompletion_eq_valuation' (z : F)
    rw [h1]
    exact (v.valuation_lt_one_iff_mem (K := F) z).symm
  have hcard : Nat.card (v.adicCompletionIntegers F ⧸ Ideal.span {p}) = Ideal.absNorm v.asIdeal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer p).1 hirr]
    exact GlobalTheory.SplitUnif.card_residueField v (algebraMap F (Fv F v)) v (fun _ => rfl) hP
  obtain ⟨m, u, hdu, hidx⟩ := relIndex_comap_lattice MO B hBbij
    (fun w hw => by rw [hBw]; exact hst w hw) hirr
  have e2 : MO.toAddSubgroup.comap B.toAddMonoidHom = M' := AddSubgroup.ext fun w => by
    rw [AddSubgroup.mem_comap, hM']
    change B w ∈ M ↔ _
    rw [hBw]
  have e1 : MO.toAddSubgroup = M := AddSubgroup.ext fun _ => Iff.rfl
  rw [e2, e1, hcard] at hidx

  have hu0 : algebraMap (v.adicCompletionIntegers F) (Fv F v) (u : v.adicCompletionIntegers F) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
  set U : (Fv F v)ˣ := Units.mk0 _ hu0 with hU
  set Pu : (Fv F v)ˣ := Units.mk0 pK hpK0 with hPu
  have hunits : x ^ b * y ^ a * U = Pu ^ m := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, U, Pu, Units.val_mk0]
    rw [← hG, ← hH, ← hBdet]
    exact hdu
  have hU1 : absV F v U = 1 := by
    have hle1 : Valued.v ((U : Fv F v)) ≤ 1 := (u : v.adicCompletionIntegers F).2
    have hnot : ¬ Valued.v ((U : Fv F v)) < 1 := fun hlt =>
      (IsLocalRing.notMem_maximalIdeal.2 u.isUnit) ((GlobalTheory.SplitUnif.mem_max v _).2 hlt)
    have hv1 : Valued.v ((U : Fv F v)) = 1 := le_antisymm hle1 (not_lt.1 hnot)
    rw [absV, hv1, WithZero.log_one, zpow_zero]
  have hP1 : absV F v Pu = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹ := by
    rw [absV, hPu, Units.val_mk0, hpv, WithZero.log_exp, _root_.zpow_neg_one]
  have hkey : absV F v x ^ b * absV F v y ^ a = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹ ^ m := by
    have h1 := congrArg (absV F v) hunits
    rw [absV_mul, absV_mul, absV_pow, absV_pow, absV_pow, hU1, mul_one, hP1] at h1
    exact h1
  rw [hidx, hkey, inv_pow, inv_inv, Nat.cast_pow]
