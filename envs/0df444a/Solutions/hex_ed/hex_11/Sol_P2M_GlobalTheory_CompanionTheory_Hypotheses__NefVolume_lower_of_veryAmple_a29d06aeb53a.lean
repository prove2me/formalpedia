-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_lower_of_veryAmple_a29d06aeb53a
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:20:45.60362+00:00
-- url     : https://prove2.me/submissions/6fd05438-0a00-48e5-b02c-398d5717a7ab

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
import Theorems.hex_6b.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_ge_of_growth_a8b90a3a98f9
import Theorems.hex_4a.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_finrank_secOver_mono_00712820745e
import Theorems.hex_52.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_smul_add_nonneg_68ca52d3b2a8
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_f4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreTwist_proof_98c359fe71a6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
theorem solution (hS : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.SectionCount.Statement)
    {y : (Σ k, ι k) → Ω} (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {d : ℕ} {a : K → ℤ}
    (hd : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hfd : ∀ b, FiniteDimensional F (secOver F y b))
    (hsh : ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Module.finrank F (secOver F y ((n : ℤ) • a + fun _ => (M : ℤ))) : ℝ) ≤
        (Module.finrank F (secOver F y ((n : ℤ) • a)) : ℝ) + C * (n : ℝ) ^ d)
    {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hva : VeryAmple F (Kleiman.SectionsOverLocalization.segreJoin y)
      ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K))) :
    ∀ ε > 0, ∀ᶠ τ : ℕ in atTop,
      (((NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (fun _ : Fin (d + 1) => (p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K)) : ℝ) -
          ((d + 1 : ℕ) : ℝ) * (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (Fin.snoc (α := fun _ => Unit ⊕ K → ℤ) (fun _ : Fin d =>
                (p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K))
              (m • baseDeg (Sum.inl () : Unit ⊕ K))) : ℝ)) / ((d + 1).factorial : ℝ)) / (p : ℝ) ^ (d + 1) - ε ≤
        (Module.finrank F (secOver F y ((τ : ℤ) • a)) : ℝ) / (τ : ℝ) ^ (d + 1) := by
  have hmod := (Kleiman.SectionsOverLocalization.SegreBase.proof F K ι Ω y hnz).1
  have hdim := (Kleiman.SectionsOverLocalization.SegreDim.proof F K ι Ω y hnz).trans hd
  obtain ⟨C, hC⟩ := hS F _ _ Ω (Kleiman.SectionsOverLocalization.segreJoin y) (Sum.inl ()) d _ m hmod hdim hva hm
  set A : ℤ := ∑ k, |a k| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hak : ∀ k, -A ≤ a k := fun k =>
    (neg_le_neg (Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k))).trans (neg_abs_le _)
  obtain ⟨C₁, hC₁⟩ := hsh (p * A.toNat)
  refine eventually_ge_of_growth (C := C) (C₁ := C₁)
    (v := fun n : ℕ => (Module.finrank F (secOver F (Kleiman.SectionsOverLocalization.segreJoin y) (n •
      ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K) -
        m • baseDeg (Sum.inl () : Unit ⊕ K)))) : ℝ)) hp (fun n hn => ?_) ?_
  · have h := hC n hn
    rw [div_mul_eq_mul_div]
    exact h
  · filter_upwards [hC₁] with τ hτ
    have hsec : ∀ n : ℕ, secOver F (Kleiman.SectionsOverLocalization.segreJoin y) (n •
        ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K) -
          m • baseDeg (Sum.inl () : Unit ⊕ K))) = secOver F y (((n * p : ℕ) : ℤ) • a) := by
      intro n
      have e0 : n • ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K) -
          m • baseDeg (Sum.inl () : Unit ⊕ K)) =
          pullDeg (((n * p : ℕ) : ℤ) • a) + (0 : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K) := by
        funext k
        cases k with
        | inl u => simp [pullDeg, baseDeg, Pi.single_apply]
        | inr k =>
          simp [pullDeg, baseDeg, Pi.single_apply]
          ring
      rw [e0, Kleiman.SectionsOverLocalization.SegreTwist.proof F K ι Ω y hnz]
      congr 1
      funext k
      simp
    beta_reduce
    rw [hsec]
    refine le_trans (Nat.cast_le.2 (finrank_secOver_mono hnz (fun k => ?_) (hfd _))) hτ
    have hdiv := Nat.div_add_mod τ p
    have hlt := Nat.mod_lt τ (by omega : p > 0)
    set t := τ / p with ht
    have hAn : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA0
    have h1 : (τ : ℤ) = p * t + ((τ % p : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
    have h2 : ((τ % p : ℕ) : ℤ) < p := by exact_mod_cast hlt
    have h3 : (0 : ℤ) ≤ ((τ % p : ℕ) : ℤ) := Int.natCast_nonneg _
    have e1 : ((t * p : ℕ) : ℤ) = p * t := by push_cast; ring
    have key := smul_add_nonneg (a := a k) (A := A) (r := ((τ % p : ℕ) : ℤ)) (p := p)
      (n := ((p * A.toNat : ℕ) : ℤ)) (hak k) hA0 h3 h2.le (by push_cast; rw [hAn])
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e1, h1]
    nlinarith
