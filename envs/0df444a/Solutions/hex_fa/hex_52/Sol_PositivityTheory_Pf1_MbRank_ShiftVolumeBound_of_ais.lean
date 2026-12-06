-- Prove2me | solution 1 for PositivityTheory.Pf1.MbRank.ShiftVolumeBound.of_ais
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:27:35.69381+00:00
-- url     : https://prove2.me/submissions/4111d39d-cf07-49a3-b16f-b39a5d7d4cee

import Mathlib
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_db.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
import Definitions.hex_d5.hex_b6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfUpper
import Definitions.hex_2a.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfAis
import Definitions.hex_61.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Objects
import Theorems.hex_d2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degreeGeneric_of_degree
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degree_of_system
import Theorems.hex_76.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Relevant_exists_coord_ne_zero
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_CompanionTheory_GenericFibre_finiteDimensional_chartLatQ
import Theorems.hex_f4.hex_02.Thm_GlobalTheory_CompanionTheory_Relay_kleiman_genericPointSectionInput
import Theorems.hex_fb.hex_b8.Thm_GlobalTheory_CompanionTheory_Relay_kleiman_input_nef_ample_section_count
import Theorems.hex_94.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_chartLatQ_eq_secOver_9731cafa74b1
import Theorems.hex_cc.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_chartLatQ_smul_f5978cee4642
import Theorems.hex_6b.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_ge_of_growth_a8b90a3a98f9
import Theorems.hex_23.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_eventually_le_of_growth_bc855e0c98e3
import Theorems.hex_4a.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_finrank_secOver_mono_00712820745e
import Theorems.hex_39.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_secOver_segre_baaad320471b
import Theorems.hex_bc.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_shiftSectionBound_b0a9ac761df6
import Theorems.hex_52.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_smul_add_nonneg_68ca52d3b2a8
import Theorems.hex_1c.hex_d4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_eval_div_pow_dad3f3c1431d
import Theorems.hex_fc.hex_a4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_multilinear_2b58e27b314e
import Theorems.hex_68.hex_25.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_tendsto_of_bounds_d44f2e6749d2
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_c6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_relDim_eq_natCast_iff_cb89d927b72d
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_72.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
import Theorems.hex_6e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
import Theorems.hex_3b.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatRank_proof_3b92c0ee55b9
import Theorems.hex_c6.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_Cond_06db5f50b039
import Theorems.hex_b3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_genIdeal_eq_65dfd2d0e700
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_e9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_nefOnF_of_nefOnGenericDeg_f1663164e24a
import Theorems.hex_3b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
import Theorems.hex_69.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_full_3f63089a169e
import Theorems.hex_fe.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiposTwist_proof_76d4c134004b
import Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
import Theorems.hex_11.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667
import Theorems.hex_ab.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BundleOfDeg_full_327da50055ec
import Theorems.hex_b6.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelDim_proof_63f25e2b2deb
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_a1.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_proof_3d75b7dc6f44
import Theorems.hex_bc.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
import Theorems.hex_f4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreTwist_proof_98c359fe71a6
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_b1.hex_6b.Thm_PositivityTheory_HtPt_Ktw_a18
import Theorems.hex_0f.hex_c8.Thm_PositivityTheory_HtPt_Ktw_a37
import Theorems.hex_6d.hex_49.Thm_PositivityTheory_HtPt_Ktw_a66
import Theorems.hex_dd.hex_62.Thm_PositivityTheory_HtPt_Ktw_a74
import Theorems.hex_92.hex_7a.Thm_PositivityTheory_HtPt_Siub_exists_multilinear
import Theorems.hex_30.hex_39.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankUpper_of_B
import Theorems.hex_75.hex_a5.Thm_PositivityTheory_Pf1_MbRank_ShiftVolumeBound_of_upper
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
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
theorem lower_of_veryAmple (hS : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.SectionCount.Statement)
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
end Main
end GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
namespace GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
theorem tendsto_finrank_veryAmple {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra F Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {d : ℕ} {ν : K → ℤ}
    (hmod : IsModelWithBase F y k₀)
    (hdim : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hva : VeryAmple F y ν) :
    Tendsto (fun n : ℕ => (Module.finrank F (secOver F y (n • ν)) : ℝ) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 ((NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => ν) : ℝ) / ((d + 1).factorial : ℝ))) := by
  have hpos : 0 < Fintype.card (ι k₀) := by
    obtain ⟨i, -⟩ := hmod.1 k₀
    exact Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨N, hN'⟩ : ∃ N, Fintype.card (ι k₀) = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨e⟩ : Nonempty (ι k₀ ≃ Fin (N + 1)) := ⟨(Fintype.equivFin _).trans (finCongr hN')⟩
  obtain ⟨Q, hQ⟩ := Kleiman.SectionsOverLocalization.BundleOfDeg.full F K ι Ω y k₀ N e hmod ν
  have hsub := (Kleiman.SectionsOverLocalization.ModelDim.proof F K ι Ω y k₀ N e _ rfl hmod (d + 1)).2 hdim
  have hvaQ := (PositivityTheory.HtPt.Ktw.a74 F K ι Ω y k₀ N e _ rfl hmod Q ν hQ).2 hva
  have hnum := PositivityTheory.HtPt.Ktw.a18 F K ι Ω y k₀ N e _ rfl hmod (d + 1) (fun _ => Q) (fun _ => ν)
    (fun _ => hQ) hsub
  obtain ⟨-, P, hdeg, hc, hev⟩ := PositivityTheory.HtPt.Ktw.a37 F Ω N _ (d + 1) Q hsub hvaQ
  have hsec : ∀ n : ℕ, (Q.toSubSystem.pow n).secs = secOver F y (n • ν) := fun n => by
    have h := PositivityTheory.HtPt.Ktw.a66 F K ι Ω y k₀ N e _ rfl hmod Q ν hQ n 0
    rw [Kleiman.twistMul, Kleiman.SubSystem.twist_twistSys_zero, zero_smul, add_zero] at h
    exact h
  have hfac : ((d + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hlim : (P.coeff (d + 1) : ℝ) =
      (NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => ν) : ℝ) / ((d + 1).factorial : ℝ) := by
    rw [eq_div_iff hfac, ← hnum]
    exact_mod_cast hc
  rw [← hlim]
  refine (tendsto_eval_div_pow P hdeg).congr' ?_
  filter_upwards [hev] with n hn
  rw [← hn, hsec n]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
end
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
section
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
namespace GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
section Nef
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]
theorem tendsto_finrank_nef (hK : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.VeryAmpleNefPlusAmple.Statement)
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
end Nef
end GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume
end
section
namespace PositivityTheory.Pf1.MbRank
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume GroundTheory.Heights₂.Heights.ForSecondHalf
noncomputable section
theorem ShiftSectionsRankB.of_degreeGeneric (hDG : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) :
    ShiftSectionsRankB.Statement := by
  intro K _ ι _ Ω _ y D A P0 hV hB hP0 hs q hq
  classical
  have := BigIffGenDeg.charZero_of_isArithVar hV
  have hy := BigIffGenDeg.coord_ne_zero_of_isArithVar hV
  set N := HermLine.zcomb A (fsH ι) (q : ℤ) 1 with hN
  have hR : ChartLatRank.Statement :=
    ChartLatRank.proof (SectionLatticeFinite.proof Closed.ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cond)
  have hrk : ∀ n : ℕ, (Module.finrank ℤ (chartLat y N.a n) : ℝ) = Module.finrank ℚ (chartLatQ y N.a n) :=
    fun n => by exact_mod_cast hR K ι Ω y N.a n hy
  obtain rfl | ⟨d, rfl⟩ : D = 0 ∨ ∃ d, D = d + 1 := by
    rcases D with _ | d
    · exact Or.inl rfl
    · exact Or.inr ⟨d, rfl⟩
  · have hconst : (fun n : ℕ => (Module.finrank ℤ (chartLat y N.a n) : ℝ) /
        ((n : ℝ) ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ))) = fun _ => (genDeg (mCoordIdeal y) 0 N.a : ℝ) := by
      funext n
      rw [hrk n, ← SectionsDimZero.full K ι Ω y N.a n (by simpa using hV)]
      simp
    rw [hconst]
    exact tendsto_const_nhds
  · have hsN : IsSemipositiveRel P0 (mCoordIdeal y) N := by
      have h := SemiposTwist.proof K ι P0 (mCoordIdeal y) A 1 q hs
      simpa [hN] using h
    have hNef : NefOnGenericDeg (mCoordIdeal y) N.a :=
      nefOnGenericDeg_of_semipos NefOnGenericOfSemipos.proof hDG hP0 hsN
    set a := N.a with ha
    obtain ⟨hK, hS⟩ := (GlobalTheory.CompanionTheory.Relay.kleiman_input_nef_ample_section_count GlobalTheory.CompanionTheory.Relay.kleiman_genericPointSectionInput).2
    have : Nonempty K := hV.1
    have hI : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.genIdeal y = mIdealOver ℚ y := LiftBirationalNef.genIdeal_eq y
    have hP := isProjVarF_map_of_isArithVar hV
    have hnz := GlobalTheory.CompanionTheory.Ar.Relevant.exists_coord_ne_zero K ι Ω y (d + 1) hV
    have hdim : FieldNumbers.relDim (mIdealOver ℚ y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)) :=
      hI ▸ (FieldNumbers.CutRegular.relDim_eq_natCast_iff _ (d + 1)).2 hP.2
    have hnef : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.IsNef ℚ y a := fun W hW hle hW1 =>
      NefPlusAmpleDegree.nefOnF_of_nefOnGenericDeg hNef W
        ⟨(Bridge.isMultiProjPrime_iff W).mp hW, (FieldNumbers.CutRegular.relDim_eq_natCast_iff W 1).1 hW1⟩
        (hI.le.trans hle)
    have hfinQ : ∀ b, FiniteDimensional ℚ (chartLatQ y b 1) := fun b =>
      GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ K ι Ω y (d + 1) b hV
    have hfd : ∀ b, FiniteDimensional ℚ (secOver ℚ y b) := fun b => by
      rw [← chartLatQ_eq_secOver]
      exact hfinQ b
    have hsh : ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        (Module.finrank ℚ (secOver ℚ y ((n : ℤ) • a + fun _ => (M : ℤ))) : ℝ) ≤
          (Module.finrank ℚ (secOver ℚ y ((n : ℤ) • a)) : ℝ) + C * (n : ℝ) ^ d := by
      intro M
      obtain ⟨C, hC⟩ := shiftSectionBound K ι Ω y (d + 1) a M (by omega) hV hB
      refine ⟨C, hC.mono fun n hn => ?_⟩
      have h := hn.2
      rw [Nat.add_sub_cancel, chartLatQ_eq_secOver, chartLatQ_eq_secOver] at h
      exact h
    have hlim := tendsto_finrank_nef hK hS hnz hdim hnef hfd hsh
    set F : ℝ := ((d + 1).factorial : ℝ) with hF
    have hfac : F ≠ 0 := by rw [hF]; exact_mod_cast (Nat.factorial_pos _).ne'
    have hgen : (genDeg (mCoordIdeal y) (d + 1) a : ℝ) =
        F * ((NumbersDVR.intNum ℚ (mIdealOver ℚ y) (fun _ : Fin (d + 1) => a) : ℝ) / F) := by
      rw [mul_div_cancel₀ _ hfac, ← hI]
      rfl
    rw [hgen]
    refine (hlim.const_mul F).congr' (Eventually.of_forall fun n => ?_)
    simp only
    rw [hrk n, ← chartLatQ_smul, chartLatQ_eq_secOver, div_div_eq_mul_div]
    ring
end
end PositivityTheory.Pf1.MbRank
end
section
namespace PositivityTheory.Pf1.MbRank
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume GroundTheory.Heights₂.Heights.ForSecondHalf
noncomputable section
theorem ShiftSectionsRankUpper.of_degreeGeneric (hDG : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) :
    ShiftSectionsRankUpper.Statement :=
  ShiftSectionsRankUpper.of_B (ShiftSectionsRankB.of_degreeGeneric hDG)
end
end PositivityTheory.Pf1.MbRank
end
section
namespace PositivityTheory.Pf1.MbRank
open GroundTheory.Heights₂.Heights.HilbertSamuel
theorem ShiftSectionsRankUpper.of_ais (hAIS : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement) :
    ShiftSectionsRankUpper.Statement :=
  ShiftSectionsRankUpper.of_degreeGeneric
    (GlobalTheory.CompanionTheory.Ar.Giv.degreeGeneric_of_degree (GlobalTheory.CompanionTheory.Ar.Giv.degree_of_system hAIS))
end PositivityTheory.Pf1.MbRank
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open GroundTheory.Heights₂.Heights.HilbertSamuel
theorem solution (hSep : ShiftSectionSeparation.Statement) (hCount : SeparatedSmallCount.Statement)
    (hAIS : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement) : ShiftVolumeBound.Statement := by
  exact ShiftVolumeBound.of_upper hSep hCount (ShiftSectionsRankUpper.of_ais hAIS)
