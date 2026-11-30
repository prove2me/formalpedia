-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefLow.refLower_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:49:24.845155+00:00
-- url     : https://prove2.me/submissions/aaac9ec6-1ebf-4b32-b435-2187ec723c3e

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_1a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnitStatement
import Definitions.hex_c4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBoundsStatement
import Definitions.hex_79.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBoundStatement
import Definitions.hex_f6.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparisonStatement
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalNormOutsideFiniteSet
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
import Theorems.hex_0e.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_lineHt_combLine_one
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_isSmoothHerm_combLine_one
import Theorems.hex_e3.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_lamDeg_le
import Theorems.hex_4e.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_flat_and_deg
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_rootHt_zero_one
import Theorems.hex_99.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_rootHt_mu_zero
import Theorems.hex_41.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_abs_entry_le
import Theorems.hex_5d.hex_26.Thm_GlobalTheory_CompanionTheory_LogLin_exists_log_affine_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_91.hex_da.Thm_GlobalTheory_T_ample_height_bounds
import Theorems.hex_36.hex_63.Thm_GlobalTheory_T_line_height_bounded_unit
import Theorems.hex_82.hex_eb.Thm_GlobalTheory_T_weighted_flag_degree_lower_bound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefLow
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefLow
theorem _root_.solution (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (R : RootModel Ψ (j + 1 + (k + 1)))
    (hA : AmpleQ R.y R.A.a) (hFl : FlatUnit R) (hFi : FibreInput R) : RefLower R := by
  classical
  obtain ⟨C, hC0, hI⟩ := hFi
  obtain ⟨⟨K₀, hK₀⟩, hB⟩ := GlobalTheory.T.ample_height_bounds R.K R.ι R.Ω R.y _ R.arith R.birational R.A R.A_smooth hA
  choose n c hn hbd using fun r => hB (R.x 1 r) (R.x_smooth 1 r)
  have hflat : ∀ τ, ∃ c' : ℝ, ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal R.y),
      |∑ l, lineHt (R.x 1 (τ, l)) L w| ≤ c' := by
    intro τ
    obtain ⟨kk, u, c0, hk, hu, hv⟩ := hFl τ
    have ha : (combLine (fun l => R.x 1 (τ, l)) fun _ => 1).a = fun b => ∑ i, R.xdeg (τ, i) b := by
      funext b
      simp [combLine, Finset.sum_apply, R.x_deg]
    obtain ⟨c', hc'⟩ := GlobalTheory.T.line_height_bounded_unit R.K R.ι R.Ω R.y _ R.arith R.birational
      (combLine (fun l => R.x 1 (τ, l)) fun _ => 1) kk u c0
      (isSmoothHerm_combLine_one _ fun l => R.x_smooth 1 _) hk (by rw [ha]; exact hu) (by rw [ha]; exact hv)
    refine ⟨c', fun L _ _ w hw => ?_⟩
    rw [← lineHt_combLine_one _ L w hw.1]
    exact hc' L w hw
  choose cf hcf using hflat
  obtain ⟨K1, hK1⟩ : ∃ v, v = |K₀| := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := hK1 ▸ abs_nonneg _
  obtain ⟨nn, hnn⟩ : ∃ v, v = ∑ r, n r := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ v, v = ∑ r, |c r| := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ v, v = ∑ τ, |cf τ| := ⟨_, rfl⟩
  have hnn0 : 0 ≤ nn := hnn ▸ Finset.sum_nonneg fun r _ => hn r
  have hcc0 : 0 ≤ cc := hcc ▸ Finset.sum_nonneg fun r _ => abs_nonneg _
  have hCs0 : 0 ≤ Cs := hCs ▸ Finset.sum_nonneg fun r _ => abs_nonneg _
  obtain ⟨f, hf⟩ : ∃ v : ℝ, v = Fintype.card Ψ := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := hf ▸ Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ v : ℝ, v = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ v : ℝ, v = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Nat.cast_nonneg _
  have hb0 : 0 ≤ b := hb ▸ Nat.cast_nonneg _
  obtain ⟨kA, hkA⟩ : ∃ v : ℝ, v = R.kA := ⟨_, rfl⟩
  have hkA1 : 1 ≤ kA := by rw [hkA]; exact_mod_cast R.kA_pos
  obtain ⟨Cf, hCf⟩ : ∃ v, v = Cs + (a + b) * C := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨n1, hn1⟩ : ∃ v, v = 2 * (f * (a * (nn * kA))) := ⟨_, rfl⟩
  have hn10 : 0 ≤ n1 := by rw [hn1]; positivity
  obtain ⟨C', hC'⟩ : ∃ v, v = f * Cf + 2 * (f * (a * (nn * K1 + cc + C))) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨Cm, hCm⟩ : ∃ v, v = C + C' := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCm]; positivity
  obtain ⟨C₁, h11, hKC, hlog⟩ := GlobalTheory.CompanionTheory.LogLin.exists_log_affine_le Cm n1 K1 hCm0 hn10 hK10
  obtain ⟨Q, hQ⟩ : ∃ v, v = 4 * f * (a + b) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ v, v = 2 * f * Cf + 2 * f * (a + b) * C := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hQC : 0 ≤ Q * C₁ := mul_nonneg hQ0 (by linarith)
  obtain ⟨D, hD⟩ : ∃ v, v = 1 + C₁ + Q * C₁ + T := ⟨_, rfl⟩
  refine ⟨D, by linarith, fun L _ _ w hw => ?_⟩

  have hhA : -K1 ≤ lineHt R.A L w := by
    have h1 := hK₀ L w hw
    have h2 : K₀ ≤ K1 := hK1 ▸ le_abs_self _
    linarith
  obtain ⟨x, hx⟩ : ∃ v, v = rootHt R 1 0 1 L w := ⟨_, rfl⟩
  have hxA : lineHt R.A L w = kA * x := by
    rw [hx, rootHt_zero_one, ← hkA]
    field_simp
  have hxK : -K1 ≤ x := by
    rw [hxA] at hhA
    nlinarith
  have hxC : -C₁ ≤ x := by linarith
  rw [← hx]
  refine ⟨by linarith, fun mu hd hmu => ?_⟩
  obtain ⟨L', iF, iN, φ, E, A, hO, hW, hS, hSl⟩ := hI L w hw
  have hbnd : ∀ r, |lineHt (R.x 1 r) L w| ≤ nn * (kA * x + K1) + cc := by
    intro r
    have h1 := hbd r L w hw
    have h2 : n r ≤ nn := hnn ▸ Finset.single_le_sum (f := n) (fun r _ => hn r) (Finset.mem_univ r)
    have h3 : |c r| ≤ cc :=
      hcc ▸ Finset.single_le_sum (f := fun r => |c r|) (fun r _ => abs_nonneg _) (Finset.mem_univ r)
    have h4 : 0 ≤ kA * x + K1 := by rw [← hxA]; linarith
    have h5 : n r * (kA * x + K1) ≤ nn * (kA * x + K1) := mul_le_mul_of_nonneg_right h2 h4
    have h6 := mul_nonneg (hn r) hK10
    have h7 := le_abs_self (c r)
    rw [hxA] at h1
    nlinarith
  have hsum : ∀ τ, |∑ l, lineHt (R.x 1 (τ, l)) L w| ≤ Cs := by
    intro τ
    refine (hcf τ L w hw).trans ((le_abs_self _).trans ?_)
    exact hCs ▸ Finset.single_le_sum (f := fun τ => |cf τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  obtain ⟨hfl, hdeg⟩ := flat_and_deg A hO (fun r => lineHt (R.x 1 r) L w) C _ Cs hW hS hbnd hsum
  simp only [← ha, ← hb, ← hf, ← hCf] at hfl hdeg
  have hy : -E.normDegree ⊤ ≤ n1 * x + Cm := by
    have e : f * Cf + 2 * (f * (a * (nn * (kA * x + K1) + cc + C))) = n1 * x + C' := by
      rw [hn1, hC']
      ring
    rw [hCm]
    linarith
  obtain ⟨y, hyy⟩ : ∃ v, v = max (-E.normDegree ⊤) 0 := ⟨_, rfl⟩
  have hp : 0 ≤ y := hyy ▸ le_max_right _ _
  obtain ⟨m, hm⟩ : ∃ v, v = C * Real.log (2 + C + y) + C := ⟨_, rfl⟩
  have hl1 : 0 ≤ Real.log (2 + C + y) := Real.log_nonneg (by linarith)
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hCCm : C ≤ Cm := by linarith
  have hl2 : Real.log (2 + C + y) ≤ Real.log (2 + Cm + y) := Real.log_le_log (by linarith) (by linarith)
  have hmC : m ≤ C₁ * Real.log (2 + C₁ + x) := by
    refine le_trans ?_ (hlog x _ hxK hy)
    rw [← hyy, hm]
    have := mul_le_mul hCCm hl2 hl1 hCm0
    linarith
  have hsl : E.slopeMax ≤ (m : EReal) := by
    rw [hm, hyy]
    exact hSl
  have hent : ∀ τ i, |mu τ i| ≤ 2 := fun τ i => (abs_entry_le mu τ i).trans hmu
  have hlow := GlobalTheory.T.weighted_flag_degree_lower_bound L' E Ψ j k A mu 2 m Cf (fun τ a b hab => hd τ a b hab) hent hm0 hsl hfl
  have hup := lamDeg_le A (fun r => lineHt (R.x 1 r) L w) C hC0 hW hS mu hent
  simp only [← ha, ← hb, ← hf] at hup
  have hab : (j : ℝ) + 1 + ((k : ℝ) + 1) = a + b := by
    rw [ha, hb]
    push_cast
    ring
  rw [hab, ← hf] at hlow
  rw [rootHt_mu_zero]
  have hl3 : 0 ≤ Real.log (2 + C₁ + x) := Real.log_nonneg (by linarith)
  have hl4 : Real.log (2 + C₁ + x) ≤ Real.log (2 + D + x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hDl : Q * C₁ * Real.log (2 + C₁ + x) ≤ D * Real.log (2 + D + x) :=
    mul_le_mul (by linarith) hl4 hl3 (by linarith)
  have hQm : Q * m ≤ Q * (C₁ * Real.log (2 + C₁ + x)) := mul_le_mul_of_nonneg_left hmC hQ0
  have e1 : f * (2 * 2 * (a + b) * m + 2 * Cf) = Q * m + 2 * f * Cf := by
    rw [hQ]
    ring
  have e2 : f * ((a + b) * (2 * C)) = 2 * f * (a + b) * C := by ring
  have e3 : Q * (C₁ * Real.log (2 + C₁ + x)) = Q * C₁ * Real.log (2 + C₁ + x) := by ring
  rw [e1] at hlow
  rw [e2] at hup
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.RefLow
