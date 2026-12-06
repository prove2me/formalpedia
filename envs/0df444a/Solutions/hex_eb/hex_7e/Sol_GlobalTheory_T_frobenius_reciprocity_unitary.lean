-- Prove2me | solution 1 for GlobalTheory.T.frobenius_reciprocity_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:23:16.140097+00:00
-- url     : https://prove2.me/submissions/54f86359-a619-4f92-9365-75244b5690c9

import Mathlib
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitaryStatement
import Theorems.hex_f5.hex_7c.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_X0_mul_blockDiag
import Theorems.hex_92.hex_be.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_apow_ofReal
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_integral_boxFn
import Theorems.hex_52.hex_b9.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_integral_mul_mul
import Theorems.hex_c4.hex_5f.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_local_form
import Theorems.hex_79.hex_49.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_omA_inv_inv_apply
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_omA_one_invT_apply
import Theorems.hex_a3.hex_43.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_omA_unit
import Theorems.hex_89.hex_dc.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_real_box_ne_zero
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_RankCoinv_Decomp_exists_box_subset
import Theorems.hex_ea.hex_31.Thm_GlobalTheory_RankCoinv_boxFn_mem_SB
import Theorems.hex_7b.hex_6f.Thm_GlobalTheory_SplitFlip_apow_add
import Theorems.hex_11.hex_96.Thm_GlobalTheory_SplitFlip_apow_inv
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_SplitFlip_omA_mem_SB
import Theorems.hex_dd.hex_e5.Thm_GlobalTheory_SplitFlip_omA_mul
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
namespace GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem frobenius_X0 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ) (ν β : kˣ →* ℂˣ), GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν →
    GlobalTheory.SmGL.IsSmoothChar β → GlobalTheory.SmGL.IsUnitaryChar β →
    ∀ Bf : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ[ℂ] GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin a) k) (Ψ₁ Ψ₁' Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
        Ψ₁'.1 = GlobalTheory.SplitFlip.omA ν β g 1 Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ (h : GL (Fin (a + b)) k) (Ψ₁ Ψ₁' Ψ₂ Ψ₂' : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
        Ψ₁'.1 = GlobalTheory.SplitFlip.omA ν β 1 h Ψ₁.1 → Ψ₂'.1 = GlobalTheory.SplitFlip.omA ν β 1 h Ψ₂.1 → Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      ∃ (L : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ) (χ : kˣ →* ℂˣ) (s : ℝ), (χ = ν ∨ χ = ν⁻¹) ∧
        (∀ Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Ψ₁, Bf Ψ₁ Ψ₂ = 0) → L Ψ₂ = 0) ∧
        (∀ (g : GL (Fin a) k) (Ψ Ψ' : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
          Ψ'.1 = (fun Y => Ψ.1 (Y * (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g.1 0 0 (1 : Matrix (Fin b) (Fin b) k))))) →
          L Ψ' = ((χ (Matrix.GeneralLinearGroup.det g) : ℂ) * GlobalTheory.SplitFlip.apow (Matrix.GeneralLinearGroup.det g) (s : ℂ)) * L Ψ) ∧
        (∀ Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), L Ψ₂ = 0 → ∃ U ∈ nhds (GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))),
          ∀ Ψ₁ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Y ∉ U, Ψ₁.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) := by
  intro k _ _ _ _ a b ν β hνs hνu hβs hβu Bf hg hh
  letI : MeasurableSpace k := borel k
  haveI : BorelSpace k := ⟨rfl⟩
  obtain ⟨_, _⟩ := GlobalTheory.SplitWeil.Model.secondCountable_and_t2_local_field (k := k)
  letI : MeasurableSpace (Matrix (Fin a) (Fin (a + b)) k) := GlobalTheory.SplitWeil.matrixMeasurableSpace
  haveI : BorelSpace (Matrix (Fin a) (Fin (a + b)) k) := inferInstanceAs (BorelSpace (Fin a → Fin (a + b) → k))
  set μ := GlobalTheory.SplitWeil.volM (Measure.addHaar : Measure k) (Fin a) (Fin (a + b)) with hμdef
  haveI : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨ϖ, hϖ⟩ := exists_isUnif (k := k)
  set X₀ := GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)) with hX₀
  have htest : ∀ U ∈ nhds X₀, ∃ Ψ₁ : SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Y ∉ U, Ψ₁.1 Y = 0) ∧
      ∫ X, Ψ₁.1 X ∂μ ≠ 0 := by
    intro U hU
    obtain ⟨n, hn⟩ := Decomp.exists_box_subset hϖ hU
    refine ⟨⟨boxFn ϖ X₀ (fun _ => n), boxFn_mem_SB ϖ X₀ _⟩,
      fun Y hY => Set.indicator_of_notMem (fun h => hY (hn h)) _, ?_⟩
    show ∫ X, boxFn ϖ X₀ (fun _ => n) X ∂μ ≠ 0
    rw [integral_boxFn]
    exact real_box_ne_zero μ ϖ n
  let P : SB (Matrix (Fin a) (Fin (a + b)) k) → Set (Matrix (Fin a) (Fin (a + b)) k) → ℂ → Prop :=
    fun Ψ₂ U c => U ∈ nhds X₀ ∧ ∀ Ψ₁ : SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Y ∉ U, Ψ₁.1 Y = 0) →
      Bf Ψ₁ Ψ₂ = (∫ X, Ψ₁.1 X ∂μ) * c
  have huniq : ∀ Ψ₂ U U' c c', P Ψ₂ U c → P Ψ₂ U' c' → c = c' := by
    rintro Ψ₂ U U' c c' ⟨hU, h⟩ ⟨hU', h'⟩
    obtain ⟨Ψ₁, hs, hi⟩ := htest (U ∩ U') (Filter.inter_mem hU hU')
    have e1 := h Ψ₁ (fun Y hY => hs Y (fun h => hY h.1))
    have e2 := h' Ψ₁ (fun Y hY => hs Y (fun h => hY h.2))
    exact mul_left_cancel₀ hi (e1.symm.trans e2)
  have hex : ∀ Ψ₂, ∃ U c, P Ψ₂ U c := fun Ψ₂ => by
    obtain ⟨U, hU, c, hc⟩ := local_form a b ν β hβs Bf hh μ Ψ₂
    exact ⟨U, c, hU, hc⟩
  choose U0 c0 hc0 using hex
  have hL : ∀ Ψ₂ U c, P Ψ₂ U c → c0 Ψ₂ = c := fun Ψ₂ U c h => huniq _ _ _ _ _ (hc0 Ψ₂) h
  let L : SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ :=
    { toFun := c0
      map_add' := fun x y => hL (x + y) (U0 x ∩ U0 y) (c0 x + c0 y) ⟨Filter.inter_mem (hc0 x).1 (hc0 y).1,
        fun Ψ₁ hs => by
          rw [map_add, (hc0 x).2 Ψ₁ (fun Y hY => hs Y (fun h => hY h.1)),
            (hc0 y).2 Ψ₁ (fun Y hY => hs Y (fun h => hY h.2)), mul_add]⟩
      map_smul' := fun r x => hL (r • x) (U0 x) (starRingEnd ℂ r * c0 x) ⟨(hc0 x).1,
        fun Ψ₁ hs => by rw [map_smulₛₗ, (hc0 x).2 Ψ₁ hs, smul_eq_mul]; ring⟩ }
  have hLapp : ∀ Ψ, L Ψ = c0 Ψ := fun _ => rfl
  refine ⟨L, ν, -((a : ℝ) + b) / 2, Or.inl rfl, ?_, ?_, ?_⟩
  · intro Ψ₂ h0
    rw [hLapp]
    exact hL _ Set.univ 0 ⟨Filter.univ_mem, fun Ψ₁ _ => by rw [h0, mul_zero]⟩
  · intro g Ψ Ψ' hΨ'
    clear htest huniq
    rw [hLapp, hLapp]
    set D : GL (Fin (a + b)) k := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g.1 0 0 (1 : Matrix (Fin b) (Fin b) k)))
      (by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; exact g.det_ne_zero)
      with hD
    have hDval : D.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks g.1 0 0 (1 : Matrix (Fin b) (Fin b) k)) := rfl
    have hgD : gdet D = gdet g := Units.ext (by
      simp only [gdet, Matrix.GeneralLinearGroup.val_det_apply, hDval]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
    have hgDi : gdet D⁻¹ = (gdet g)⁻¹ := by
      show Matrix.GeneralLinearGroup.det D⁻¹ = _
      rw [map_inv]; exact congrArg (·⁻¹) hgD
    have hfixM : X₀ * D.val = g.val * X₀ := X0_mul_blockDiag g.val
    have hfix : (g⁻¹).val * X₀ * D.val = X₀ := by
      rw [Matrix.mul_assoc, hfixM, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    set x := gdet g with hx
    set h : GL (Fin (a + b)) k := invT D with hh_def
    let r : ℂ := (β x : ℂ) * apow x ((-(a : ℝ) / 2 : ℝ) : ℂ)
    let Ψh : SB (Matrix (Fin a) (Fin (a + b)) k) := ⟨omA ν β 1 h Ψ.1, omA_mem_SB ν β 1 h Ψ.2⟩
    have hβx : (β x : ℂ) ≠ 0 := Units.ne_zero _
    have e1 : Ψ' = r • Ψh := by
      apply Subtype.ext
      funext Y
      show Ψ'.1 Y = r * omA ν β 1 (invT D) Ψ.1 Y
      rw [hΨ', omA_one_invT_apply, hgD]
      show Ψ.1 (Y * D.val) = _
      have : apow x ((-(a : ℝ) / 2 : ℝ) : ℂ) * apow x ((a : ℂ) / 2) = 1 := by
        rw [← apow_add]; push_cast; ring_nf; exact apow_zero x
      simp only [r]
      rw [show ∀ u v w z : ℂ, u * v * (u⁻¹ * w * z) = (u * u⁻¹) * (v * w) * z from fun _ _ _ _ => by ring,
        mul_inv_cancel₀ hβx, this]
      ring

    let U' : Set (Matrix (Fin a) (Fin (a + b)) k) := (fun Y => (g⁻¹).val * Y * D.val) ⁻¹' U0 Ψ
    have hU' : U' ∈ nhds X₀ := by
      have hcont : Continuous fun Y : Matrix (Fin a) (Fin (a + b)) k => (g⁻¹).val * Y * D.val :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      have := hcont.continuousAt (x := X₀) |>.preimage_mem_nhds (by rw [hfix]; exact (hc0 Ψ).1)
      exact this
    refine hL Ψ' U' _ ⟨hU', fun Ψ₁ hs => ?_⟩
    let Ψ₁' : SB (Matrix (Fin a) (Fin (a + b)) k) := ⟨omA ν β g⁻¹ h⁻¹ Ψ₁.1, omA_mem_SB ν β g⁻¹ h⁻¹ Ψ₁.2⟩
    let Ψ₁'' : SB (Matrix (Fin a) (Fin (a + b)) k) := ⟨omA ν β 1 h⁻¹ Ψ₁.1, omA_mem_SB ν β 1 h⁻¹ Ψ₁.2⟩
    have s1 : Bf Ψ₁ Ψh = Bf Ψ₁'' Ψ := by
      refine hh h Ψ₁'' Ψ₁ Ψ Ψh ?_ rfl
      show Ψ₁.1 = omA ν β 1 h (omA ν β 1 h⁻¹ Ψ₁.1)
      rw [← omA_mul, mul_one, mul_inv_cancel, omA_unit]
    have s2 : Bf Ψ₁' Ψ = Bf Ψ₁'' Ψ := by
      refine hg g⁻¹ Ψ₁'' Ψ₁' Ψ ?_
      show omA ν β g⁻¹ h⁻¹ Ψ₁.1 = omA ν β g⁻¹ 1 (omA ν β 1 h⁻¹ Ψ₁.1)
      rw [← omA_mul, mul_one, one_mul]
    have hs' : ∀ Y ∉ U0 Ψ, Ψ₁'.1 Y = 0 := by
      intro Y hY
      show omA ν β g⁻¹ (invT D)⁻¹ Ψ₁.1 Y = 0
      rw [omA_inv_inv_apply]
      have : g.val * Y * (D⁻¹).val ∉ U' := by
        show ¬ ((g⁻¹).val * (g.val * Y * (D⁻¹).val) * D.val ∈ U0 Ψ)
        rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
          Units.inv_mul, Matrix.mul_one]
      rw [hs _ this, mul_zero]
    have s3 := (hc0 Ψ).2 Ψ₁' hs'
    have hint : ∫ X, Ψ₁'.1 X ∂μ = (ν x : ℂ) * β x * apow x (((a + b : ℕ) : ℂ) / 2) * apow x (-(a : ℂ) / 2) *
        (apow x (-((a + b : ℕ) : ℂ)) * apow x (a : ℂ) * ∫ X, Ψ₁.1 X ∂μ) := by
      have : ∀ X, Ψ₁'.1 X = (ν x : ℂ) * β x * apow x (((a + b : ℕ) : ℂ) / 2) * apow x (-(a : ℂ) / 2) *
          Ψ₁.1 (g.val * X * (D⁻¹).val) := fun X => by
        show omA ν β g⁻¹ (invT D)⁻¹ Ψ₁.1 X = _
        rw [omA_inv_inv_apply, hgD]
      simp_rw [this]
      rw [integral_const_mul, hμdef, integral_mul_mul, hgDi, apow_inv, neg_neg]
    have hconj : starRingEnd ℂ r = starRingEnd ℂ (β x : ℂ) * apow x ((-(a : ℝ) / 2 : ℝ) : ℂ) := by
      simp only [r, map_mul]
      rw [apow_ofReal, Complex.conj_ofReal]
    have hββ : starRingEnd ℂ (β x : ℂ) * β x = 1 := by
      rw [Complex.conj_mul', hβu x]; simp
    have hA : apow x ((-(a : ℝ) / 2 : ℝ) : ℂ) * apow x (((a + b : ℕ) : ℂ) / 2) * apow x (-(a : ℂ) / 2) *
        apow x (-((a + b : ℕ) : ℂ)) * apow x (a : ℂ) = apow x ((-((a : ℝ) + b) / 2 : ℝ) : ℂ) := by
      rw [← apow_add, ← apow_add, ← apow_add, ← apow_add]
      congr 1
      push_cast
      ring
    rw [e1, map_smulₛₗ, smul_eq_mul, s1, ← s2, s3, hint, hconj]
    linear_combination ((ν x : ℂ) * c0 Ψ * (∫ X, Ψ₁.1 X ∂μ) * (apow x ((-(a : ℝ) / 2 : ℝ) : ℂ) *
      apow x (((a + b : ℕ) : ℂ) / 2) * apow x (-(a : ℂ) / 2) * apow x (-((a + b : ℕ) : ℂ)) * apow x (a : ℂ))) * hββ +
      ((ν x : ℂ) * c0 Ψ * (∫ X, Ψ₁.1 X ∂μ)) * hA
  · intro Ψ₂ h0
    rw [hLapp] at h0
    exact ⟨U0 Ψ₂, (hc0 Ψ₂).1, fun Ψ₁ hs => by rw [(hc0 Ψ₂).2 Ψ₁ hs, h0, mul_zero]⟩
end GlobalTheory.BlockDiagonalOmegaIdentities
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ) (ν β : kˣ →* ℂˣ), GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν →
    GlobalTheory.SmGL.IsSmoothChar β → GlobalTheory.SmGL.IsUnitaryChar β →
    ∀ Bf : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ[ℂ] GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin a) k) (Ψ₁ Ψ₁' Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
        Ψ₁'.1 = GlobalTheory.SplitFlip.omA ν β g 1 Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ (h : GL (Fin (a + b)) k) (Ψ₁ Ψ₁' Ψ₂ Ψ₂' : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
        Ψ₁'.1 = GlobalTheory.SplitFlip.omA ν β 1 h Ψ₁.1 → Ψ₂'.1 = GlobalTheory.SplitFlip.omA ν β 1 h Ψ₂.1 → Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      ∃ (L : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ) (χ : kˣ →* ℂˣ) (s : ℝ), (χ = ν ∨ χ = ν⁻¹) ∧
        (∀ Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Ψ₁, Bf Ψ₁ Ψ₂ = 0) → L Ψ₂ = 0) ∧
        (∀ (g : GL (Fin a) k) (Ψ Ψ' : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k)),
          Ψ'.1 = (fun Y => Ψ.1 (Y * (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g.1 0 0 (1 : Matrix (Fin b) (Fin b) k))))) →
          L Ψ' = ((χ (Matrix.GeneralLinearGroup.det g) : ℂ) * GlobalTheory.SplitFlip.apow (Matrix.GeneralLinearGroup.det g) (s : ℂ)) * L Ψ) ∧
        (∀ Ψ₂ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), L Ψ₂ = 0 → ∃ U ∈ nhds (GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))),
          ∀ Ψ₁ : GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Y ∉ U, Ψ₁.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) := by
  first | exact @GlobalTheory.BlockDiagonalOmegaIdentities.frobenius_X0 | exact GlobalTheory.BlockDiagonalOmegaIdentities.frobenius_X0 | (intros; apply GlobalTheory.BlockDiagonalOmegaIdentities.frobenius_X0 <;> assumption)
