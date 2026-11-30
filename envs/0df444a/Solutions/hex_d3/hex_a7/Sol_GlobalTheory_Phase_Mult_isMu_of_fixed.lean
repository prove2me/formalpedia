-- Prove2me | solution 1 for GlobalTheory.Phase.Mult.isMu_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:12.500733+00:00
-- url     : https://prove2.me/submissions/023b1ad1-aac7-403d-8224-0ae2ab4e4765

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_69.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledRowTestFunctionPropertiesStatement
import Definitions.hex_33.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComplexPhaseCalculusRootOfUnity
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhasesStatement
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumnsStatement
import Definitions.hex_2a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootOfUnityPhaseVacuumSiegelThetaTransformStatement
import Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MultiplierSqMulDetUnitaryColumnChange
import Theorems.hex_0d.hex_98.Thm_P2M_GlobalTheory_Phase_Mult_thS_smul__b821b007031e
import Theorems.hex_f4.hex_db.Thm_P2M_GlobalTheory_Phase_Mult_isSB_smul__1709a45bcb61
import Theorems.hex_e7.hex_52.Thm_GlobalTheory_Phase_Mult_quad_blk
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_Phase_Calc_isMu_of_ph
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_Phase_Calc_ph_cancel
import Theorems.hex_2b.hex_13.Thm_GlobalTheory_SW_canon_exponent_invariant
import Theorems.hex_2d.hex_01.Thm_GlobalTheory_SW_eq_of_thS_eq
import Theorems.hex_72.hex_57.Thm_GlobalTheory_SW_exists_weil_of_symplectic
import Theorems.hex_f0.hex_63.Thm_GlobalTheory_T_doubledRowTestFunction_properties
import Theorems.hex_b0.hex_82.Thm_GlobalTheory_T_rootOfUnityPhaseVacuum_siegelThetaTransform
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Real
open GlobalTheory GlobalTheory.Phase GlobalTheory.Phase.Mult
namespace GlobalTheory.Phase.Mult
theorem _root_.solution {n g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel (Fin g))
    {s : Matrix ((Fin n × Fin g) ⊕ (Fin n × Fin g)) ((Fin n × Fin g) ⊕ (Fin n × Fin g)) ℚ}
    (hs : s ∈ Matrix.symplecticGroup (Fin n × Fin g) ℚ) (hfix : spAct s (blk n τ) = blk n τ)
    {d t : ℂ} (hd : (spDen s (blk n τ)).det * d = 1) (hd1 : ‖d‖ = 1) (ht : ‖t‖ = 1)
    {φ φ' : Matrix (Fin n) (Fin g) ℚ → ℂ} (hφ : PV φ) (hφ' : PV φ') (h0 : φ' ≠ 0)
    (H : ∀ ζ ζ' : Fin n × Fin g → ℂ, ζ' = ζ ᵥ* (spDen s (blk n τ))⁻¹ →
      cexp (π / 2 * ∑ k, (fun i => ζ' (k, i)) ⬝ᵥ (τ.map fun z => (z.im : ℂ))⁻¹ *ᵥ fun i => ζ' (k, i)) *
        thS φ' τ (fun k i => ζ' (k, i)) =
      t * (cexp (π / 2 * ∑ k, (fun i => ζ (k, i)) ⬝ᵥ (τ.map fun z => (z.im : ℂ))⁻¹ *ᵥ fun i => ζ (k, i)) *
        thS φ τ (fun k i => ζ (k, i)))) : IsMu (t ^ 2 * d) := by
  classical
  set B := blk n τ with hB
  set D := spDen s B with hD
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
  have hsb : IsSB φ := by
    obtain ⟨A, ε, hv⟩ := hφ.1
    exact hv.sb
  have hsb' : IsSB φ' := by
    obtain ⟨A, ε, hv⟩ := hφ'.1
    exact hv.sb
  obtain ⟨hpvd, -, hsbd, -, hτB⟩ := GlobalTheory.T.doubledRowTestFunction_properties n g φ
  obtain ⟨hpvd', hned', hsbd', -, hτB'⟩ := GlobalTheory.T.doubledRowTestFunction_properties n g φ'
  obtain ⟨hBs, hthS, hImB⟩ := hτB τ hτ
  obtain ⟨-, hthS', -⟩ := hτB' τ hτ

  have hrel : ∀ ζ : Fin n × Fin g → ℂ, thS φ' τ (fun k i => (ζ ᵥ* D⁻¹) (k, i)) =
      t * cexp (π * I * (ζ ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ ζ)) * thS φ τ (fun k i => ζ (k, i)) := by
    intro ζ
    have h1 := H ζ (ζ ᵥ* D⁻¹) rfl
    have hq : ∀ v : Fin n × Fin g → ℂ,
        ∑ k, (fun i => v (k, i)) ⬝ᵥ (τ.map fun z => (z.im : ℂ))⁻¹ *ᵥ (fun i => v (k, i)) =
          v ⬝ᵥ (B.map fun z => (z.im : ℂ))⁻¹ *ᵥ v := by
      intro v
      rw [hImB, quad_blk]
    rw [hq ζ, hq (ζ ᵥ* D⁻¹)] at h1
    have hc := canon_exponent_invariant (Fin n × Fin g) s hs B hBs ζ
    rw [hfix] at hc
    set a := ζ ⬝ᵥ (B.map fun z => (z.im : ℂ))⁻¹ *ᵥ ζ
    set a' := (ζ ᵥ* D⁻¹) ⬝ᵥ (B.map fun z => (z.im : ℂ))⁻¹ *ᵥ (ζ ᵥ* D⁻¹)
    set e := ζ ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ ζ
    have ha' : a' = a - 2 * I * e := by rw [← hc]; ring
    have hexp : cexp (π / 2 * a') = cexp (π / 2 * a) * cexp (-(π * I * e)) := by
      rw [← Complex.exp_add, ha']
      congr 1
      ring
    rw [hexp] at h1
    have hne : cexp (π / 2 * a) ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (-(π * I * e)) * thS φ' τ (fun k i => (ζ ᵥ* D⁻¹) (k, i)) =
        t * thS φ τ (fun k i => ζ (k, i)) := by
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, h1]
      ring
    calc thS φ' τ (fun k i => (ζ ᵥ* D⁻¹) (k, i))
        = cexp (π * I * e) * (cexp (-(π * I * e)) * thS φ' τ (fun k i => (ζ ᵥ* D⁻¹) (k, i))) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = t * cexp (π * I * e) * thS φ τ (fun k i => ζ (k, i)) := by
          rw [h2]
          ring

  have hdup : ∀ Z : Fin 2 → Fin n × Fin g → ℂ, thS (dup φ') B (fun k => Z k ᵥ* D⁻¹) =
      t ^ 2 * cexp (π * I * ∑ k, Z k ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ Z k) * thS (dup φ) B Z := by
    intro Z
    rw [hthS' hsb', hthS hsb, hrel (Z 0), hrel (Z 1), Fin.sum_univ_two, mul_add, Complex.exp_add]
    ring
  have heven : Even (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]
    exact even_two
  obtain ⟨ω, hω⟩ := exists_weil_of_symplectic (Fin 2) (Fin n × Fin g) s heven hs
  obtain ⟨hsbω, hTω, -⟩ := hω (dup φ) (hsbd hsb)
  have hT : ∀ Z : Fin 2 → Fin n × Fin g → ℂ,
      cexp (π * I * ∑ k, Z k ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ Z k) * thS (dup φ) B Z =
        d * thS (ω (dup φ)) B (fun k => Z k ᵥ* D⁻¹) := by
    intro Z
    have h1 := hTω B hBs Z
    rw [hfix, Fintype.card_fin] at h1
    rw [h1]
    calc cexp (π * I * ∑ k, Z k ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ Z k) * thS (dup φ) B Z
        = (D.det * d) * (cexp (π * I * ∑ k, Z k ⬝ᵥ (D⁻¹ * qm s.toBlocks₂₁) *ᵥ Z k) *
            thS (dup φ) B Z) := by rw [hd, one_mul]
      _ = _ := by ring
  have hall : ∀ W : Fin 2 → Fin n × Fin g → ℂ,
      thS (dup φ') B W = thS ((t ^ 2 * d) • ω (dup φ)) B W := by
    intro W
    have hW : W = fun k => (W k ᵥ* D) ᵥ* D⁻¹ := by
      funext k
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hDu, Matrix.vecMul_one]
    rw [thS_smul', hW, hdup, mul_assoc, hT, ← hW]
    ring
  have heq := eq_of_thS_eq (Fin 2) (Fin n × Fin g) (dup φ') ((t ^ 2 * d) • ω (dup φ))
    (hsbd' hsb') (isSB_smul' _ hsbω) B hBs hall
  have hpvω : PV (ω (dup φ)) :=
    GlobalTheory.T.rootOfUnityPhaseVacuum_siegelThetaTransform (Fin 2) (Fin n × Fin g) heven s hs (dup φ) (ω (dup φ)) hsbω hTω (hpvd hφ)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (hned' h0)
  have hxe : dup φ' x = (t ^ 2 * d) * ω (dup φ) x := by
    rw [heq]
    rfl
  have hb0 : ω (dup φ) x ≠ 0 := by
    intro hz
    apply hx
    rw [hxe, hz, mul_zero]
    rfl
  have hph : Ph (t ^ 2 * d) :=
    GlobalTheory.Phase.Calc.ph_cancel hb0 (hpvω.2 x) (hxe ▸ (hpvd' hφ').2 x)
  refine GlobalTheory.Phase.Calc.isMu_of_ph hph ?_
  rw [norm_mul, norm_pow, ht, hd1]
  norm_num
end GlobalTheory.Phase.Mult
