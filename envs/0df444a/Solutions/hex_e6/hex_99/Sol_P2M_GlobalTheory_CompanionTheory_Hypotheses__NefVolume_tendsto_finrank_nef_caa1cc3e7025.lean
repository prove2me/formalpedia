-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_finrank_nef_caa1cc3e7025
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:01:33.199638+00:00
-- url     : https://prove2.me/submissions/e1d848b3-384c-45ef-80d3-9b1a99261b0f

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_1b.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNorm
import Definitions.hex_7e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShift
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoordNeZero
import Definitions.hex_b4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInput
import Definitions.hex_ce.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCount
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
import Theorems.hex_23.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
import Theorems.hex_4a.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_finrank_secOver_mono_00712820745e
import Theorems.hex_ed.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_lower_of_veryAmple_a29d06aeb53a
import Theorems.hex_39.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_secOver_segre_baaad320471b
import Theorems.hex_52.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_smul_add_nonneg_68ca52d3b2a8
import Theorems.hex_b2.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_finrank_veryAmple_85a1cf74810c
import Theorems.hex_fc.hex_a4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_multilinear_2b58e27b314e
import Theorems.hex_68.hex_25.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_of_bounds_d44f2e6749d2
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_a1.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_proof_3d75b7dc6f44
import Theorems.hex_bc.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_92.hex_7a.Thm_PositivityTheory_HtPt_Siub_exists_multilinear
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
namespace GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
section Main
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]
theorem upper_of_veryAmple {y : (Σ k, ι k) → Ω} (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {d : ℕ} {a : K → ℤ}
    (hd : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hfd : ∀ b, FiniteDimensional F (secOver F y b)) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hva : VeryAmple F (Kleiman.SectionsOverLocalization.segreJoin y)
      ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K))) :
    ∀ ε > 0, ∀ᶠ τ : ℕ in atTop,
      (Module.finrank F (secOver F y ((τ : ℤ) • a)) : ℝ) / (τ : ℝ) ^ (d + 1) ≤
        (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (fun _ : Fin (d + 1) => (p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K)) : ℝ) /
          ((d + 1).factorial : ℝ) / (p : ℝ) ^ (d + 1) + ε := by
  have hmod := (Kleiman.SectionsOverLocalization.SegreBase.proof F K ι Ω y hnz).1
  have hdim := (Kleiman.SectionsOverLocalization.SegreDim.proof F K ι Ω y hnz).trans hd
  have hu := tendsto_finrank_veryAmple hmod hdim hva
  refine eventually_le_of_growth hp hu ?_
  set A : ℤ := ∑ k, |a k| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hak : ∀ k, -A ≤ a k := fun k =>
    (neg_le_neg (Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k))).trans (neg_abs_le _)
  filter_upwards [eventually_ge_atTop (p * p * A.toNat)] with τ hτ
  rw [secOver_segre y hnz a]
  have hfin := hfd ((((τ / p + 1) * p : ℕ) : ℤ) • a + fun _ => ((((τ / p + 1) * m : ℕ)) : ℤ))
  refine Nat.cast_le.2 (finrank_secOver_mono hnz (fun k => ?_) hfin)
  have hdiv := Nat.div_add_mod τ p
  have hlt := Nat.mod_lt τ (by omega : p > 0)
  set t := τ / p with ht
  have htA : p * A.toNat ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 (by
    rw [show p * A.toNat * p = p * p * A.toNat by ring]
    exact hτ)
  have hAn : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA0
  have h1 : (τ : ℤ) = p * t + ((τ % p : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
  have h2 : ((τ % p : ℕ) : ℤ) < p := by exact_mod_cast hlt
  have h3 : (0 : ℤ) ≤ ((τ % p : ℕ) : ℤ) := Int.natCast_nonneg _
  have e1 : (((t + 1) * p : ℕ) : ℤ) = p * t + p := by push_cast; ring
  have h4 : (p : ℤ) * A ≤ (((t + 1) * m : ℕ) : ℤ) := by
    have h5 : t ≤ (t + 1) * m := by nlinarith
    have h6 : p * A.toNat ≤ (t + 1) * m := htA.trans h5
    rw [← hAn]
    exact_mod_cast h6
  have key := smul_add_nonneg (a := a k) (A := A) (r := (((t + 1) * p : ℕ) : ℤ) - τ) (p := p)
    (n := (((t + 1) * m : ℕ) : ℤ)) (hak k) hA0 (by rw [e1, h1]; linarith) (by rw [e1, h1]; linarith) h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e2 : ((((t + 1) * p : ℕ) : ℤ) - τ) * a k = (((t + 1) * p : ℕ) : ℤ) * a k - τ * a k := by ring
  linarith
end Main
end GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]
theorem solution (hK : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.VeryAmpleNefPlusAmple.Statement)
    (hS : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.SectionCount.Statement)
    {y : (Σ k, ι k) → Ω} (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {d : ℕ} {a : K → ℤ}
    (hd : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hnef : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.IsNef F y a)
    (hfd : ∀ b, FiniteDimensional F (secOver F y b))
    (hsh : ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Module.finrank F (secOver F y ((n : ℤ) • a + fun _ => (M : ℤ))) : ℝ) ≤
        (Module.finrank F (secOver F y ((n : ℤ) • a)) : ℝ) + C * (n : ℝ) ^ d) :
    Tendsto (fun τ : ℕ => (Module.finrank F (secOver F y ((τ : ℤ) • a)) : ℝ) / (τ : ℝ) ^ (d + 1)) atTop
      (𝓝 ((NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => a) : ℝ) / ((d + 1).factorial : ℝ))) := by
  have hmod := (Kleiman.SectionsOverLocalization.SegreBase.proof F K ι Ω y hnz).1
  have hdim := (Kleiman.SectionsOverLocalization.SegreDim.proof F K ι Ω y hnz).trans hd
  have hnef' := (Kleiman.SectionsOverLocalization.SegreNef.proof Kleiman.SectionsOverLocalization.SegreDim.proof Kleiman.SectionsOverLocalization.SegreNum.proof
    F K ι Ω y hnz a).2 hnef
  have hP := Kleiman.SectionsOverLocalization.isMultiProjPrime_mIdealOver (S := F) (Kleiman.SectionsOverLocalization.segreJoin y) hmod.1
  obtain ⟨f, hf⟩ := PositivityTheory.HtPt.Siub.exists_multilinear (M := Unit ⊕ K → ℤ) (n := d + 1)
    (fun v => NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y)) v)
    (FieldNumbers.IntNumAdd.full F (Unit ⊕ K) _ (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y)) hP.multiHomog
      hP.relevant (d + 1) hdim)
  set β : Unit ⊕ K → ℤ := pullDeg (K₁ := Unit) a with hβ
  set e : Unit ⊕ K → ℤ := baseDeg (Sum.inl () : Unit ⊕ K) with he
  have hG : NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => a) = f (fun _ => β) := by
    rw [hf]
    exact (Kleiman.SectionsOverLocalization.SegreNum.proof F K ι Ω y hnz (d + 1) (fun _ => a)).symm
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hΦ : Tendsto (fun q : ℕ => (f (fun _ => (q : ℤ) • β + e) : ℝ) / (q : ℝ) ^ (d + 1) /
      ((d + 1).factorial : ℝ)) atTop (𝓝 ((f (fun _ => β) : ℝ) / ((d + 1).factorial : ℝ))) :=
    (tendsto_multilinear f β e).div_const _
  have hΨ : Tendsto (fun q : ℕ => ((d + 1 : ℕ) : ℝ) * ((fixLast f e (fun _ => (q : ℤ) • β + e) : ℝ) / (q : ℝ) ^ d *
      (1 / (q : ℝ))) / ((d + 1).factorial : ℝ)) atTop (𝓝 0) := by
    have h := (((tendsto_multilinear (fixLast f e) β e).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul ((d + 1 : ℕ) : ℝ)).div_const
        ((d + 1).factorial : ℝ)
    simpa using h
  have key : ∀ q : ℕ, 1 ≤ q → ∃ p m : ℕ, 1 ≤ p ∧ 1 ≤ m ∧ p = q * m ∧
      VeryAmple F (Kleiman.SectionsOverLocalization.segreJoin y) ((p • β) + (m : ℤ) • e) := by
    intro q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
    obtain ⟨p, m, hp, hm, hva⟩ := hK (d + 1) F _ _ Ω (Kleiman.SectionsOverLocalization.segreJoin y) (Sum.inl ()) hmod hdim β
      hnef' (1 / (q : ℚ)) (by positivity)
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
    have hmpos : 0 < m := by
      have : (0 : ℚ) < m := by rw [hm]; positivity
      exact_mod_cast this
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hmpos.le
    have hr : 1 ≤ r := by exact_mod_cast hmpos
    have hpq : p = q * r := by
      have h1 : (r : ℚ) * q = p := by
        have h2 : ((r : ℤ) : ℚ) = p * (1 / (q : ℚ)) := hm
        push_cast at h2
        rw [h2]
        field_simp
      have h3 : r * q = p := by exact_mod_cast h1
      rw [← h3, mul_comm]
    exact ⟨p, r, hp, hr, hpq, hva⟩
  rw [hG]
  have hν : ∀ {p m q : ℕ}, p = q * m → (p • β) + (m : ℤ) • e = (m : ℤ) • ((q : ℤ) • β + e) := by
    intro p m q hpq
    subst hpq
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hF : ∀ {p m q : ℕ}, p = q * m → f (fun _ => (p • β) + (m : ℤ) • e) =
      (m : ℤ) ^ (d + 1) * f (fun _ => (q : ℤ) • β + e) := by
    intro p m q hpq
    have h := f.map_smul_univ (fun _ => (m : ℤ)) (fun _ => (q : ℤ) • β + e)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [hν hpq]
    exact h
  have hX : ∀ {p m q : ℕ}, 1 ≤ q → 1 ≤ m → p = q * m →
      (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
        (fun _ : Fin (d + 1) => (p • β) + (m : ℤ) • e) : ℝ) / ((d + 1).factorial : ℝ) / (p : ℝ) ^ (d + 1) =
      (f (fun _ => (q : ℤ) • β + e) : ℝ) / (q : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    intro p m q hq hm hpq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hf0 := hfac.ne'
    rw [← hf (fun _ => (p • β) + (m : ℤ) • e), hF hpq, hpq]
    push_cast
    rw [mul_pow]
    field_simp
  refine tendsto_of_bounds hΦ hΨ (fun q hq ε hε => ?_) (fun q hq ε hε => ?_)
  · obtain ⟨p, m, hp, hm, hpq, hva⟩ := key q hq
    refine (upper_of_veryAmple hnz hd hfd hp hm hva ε hε).mono fun τ hτ => hτ.trans_eq ?_
    exact congrArg (· + ε) (hX hq hm hpq)
  · obtain ⟨p, m, hp, hm, hpq, hva⟩ := key q hq
    have hs : Fin.snoc (α := fun _ => Unit ⊕ K → ℤ) (fun _ : Fin d => (p • β) + (m : ℤ) • e) (m • e) =
        fun i => (m : ℤ) • (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ)
          (fun _ : Fin d => (q : ℤ) • β + e) e : Fin (d + 1) → Unit ⊕ K → ℤ) i := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, natCast_zsmul]
      · simp only [Fin.snoc_castSucc, hν hpq]
    have hS1 : f (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ) (fun _ : Fin d => (p • β) + (m : ℤ) • e) (m • e)) =
        (m : ℤ) ^ (d + 1) * fixLast f e (fun _ => (q : ℤ) • β + e) := by
      have h := f.map_smul_univ (fun _ => (m : ℤ))
        (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ) (fun _ : Fin d => (q : ℤ) • β + e) e)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      rw [hs]
      exact h
    have hY : (((NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (fun _ : Fin (d + 1) => (p • β) + (m : ℤ) • e) : ℝ) -
          ((d + 1 : ℕ) : ℝ) * (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ) (fun _ : Fin d => (p • β) + (m : ℤ) • e) (m • e)) : ℝ)) /
            ((d + 1).factorial : ℝ)) / (p : ℝ) ^ (d + 1) =
        (f (fun _ => (q : ℤ) • β + e) : ℝ) / (q : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) -
          ((d + 1 : ℕ) : ℝ) * ((fixLast f e (fun _ => (q : ℤ) • β + e) : ℝ) / (q : ℝ) ^ d * (1 / (q : ℝ))) /
            ((d + 1).factorial : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hf0 := hfac.ne'
      rw [← hf (fun _ => (p • β) + (m : ℤ) • e), ← hf (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ)
        (fun _ : Fin d => (p • β) + (m : ℤ) • e) (m • e)), hF hpq, hS1, hpq]
      have hqd : (q : ℝ) ^ (d + 1) = (q : ℝ) ^ d * q := pow_succ _ _
      push_cast
      rw [mul_pow, hqd]
      field_simp
    refine (lower_of_veryAmple hS hnz hd hfd hsh hp hm hva ε hε).mono fun τ hτ => le_trans (le_of_eq ?_) hτ
    exact (congrArg (· - ε) hY).symm
