-- Prove2me | solution 1 for GlobalTheory.MomT.ThShape.thInd_shape
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:04:18.189028+00:00
-- url     : https://prove2.me/submissions/3ec9a0d2-a0ce-48b9-9ce2-669f00550b22

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_MomT_ThShape_Wx_mul
import Theorems.hex_54.hex_83.Thm_GlobalTheory_MomT_ThShape_Wx_sum
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_MomT_ThShape_coc_int_twO
import Theorems.hex_6b.hex_e1.Thm_GlobalTheory_MomT_ThShape_embH_injective
import Theorems.hex_9c.hex_6b.Thm_GlobalTheory_MomT_ThShape_expS_cases
import Theorems.hex_4f.hex_9c.Thm_GlobalTheory_MomT_ThShape_expS_conj
import Theorems.hex_92.hex_b7.Thm_GlobalTheory_MomT_ThShape_hatS_ind
import Theorems.hex_20.hex_e6.Thm_GlobalTheory_MomT_ThShape_loc_index_ne_zero
import Theorems.hex_d8.hex_e8.Thm_GlobalTheory_MomT_ThShape_mem_loc_self
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_MomT_ThShape_relIndex_dvd_of_le
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_MomT_ThShape_repsOf_spec
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_MomT_ThShape_reps_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_MomT_ThShape_reps_shift
import Theorems.hex_7a.hex_1c.Thm_GlobalTheory_MomT_ThShape_sum_reps_eq
import Theorems.hex_55.hex_3d.Thm_GlobalTheory_MomT_ThShape_two_lifts
import Theorems.hex_1c.hex_f4.Thm_GlobalTheory_RepsMod_reps_facts
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.MomT.ThShape
section Main
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem volC_pos (hFG : A.AA.FG) (hAA : A.AA ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 X.E))) {N : Submodule (𝓞 X.E) (Sp X.E a)}
    {N' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : IsSdLat N) (hN' : IsSdLat N') : 0 < volC A.AA S N N' := by
  have s1 : IsSdLat (Formalism.L2.Col.stdLat X.E a) := ⟨stdLat_lattice, stdLat_unimodular⟩
  have s2 : IsSdLat (Formalism.L2.Col.stdLat X.E b) := ⟨stdLat_lattice, stdLat_unimodular⟩
  refine Finset.prod_pos fun P _ => div_pos ?_ ?_
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA hN hN' s1 s2 P))
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (loc_index_ne_zero A hFG hAA s1 s2 hN hN' P))
end Main
end GlobalTheory.MomT.ThShape
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem solution : ∀ (X : Fields) (A : Amb X) (a b : ℕ) (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (cA c : ℕ), X.Ok → A.LaHyp a b S → A.AA ≠ ⊥ → IsSdLat N → IsSdLat N' → 0 < cA → 0 < c → ∃ n : ℕ, n ≠ 0 ∧ n ∣ (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ∧ ∀ x ∈ divLat cA (homAt S N N'), ∀ t ∈ halfAO S (per A N N') (cA * c), t - x ∈ mulLat c (homAt S N N') → ∀ R : Finset (HomE X.E a b), IsReps (per A N N').toAddSubgroup (halfBO S (per A N N') c).toAddSubgroup R → A.thInd S N N' c x = fun z => (n : ℂ)⁻¹ * Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) z := by
  intro X A a b S N N' cA c hX ⟨hδ, hT, hS, hU, hFG, hLa⟩ hAA hN hN' hcA hc
  obtain ⟨hfix, hL⟩ := hLa N N' hN hN'
  obtain ⟨-, -, hidx, hloc⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hAA hN hN'
  have hinj := embH_injective A (a := a) (b := b) hδ hT
  have hc0 : (c : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hBB : ∀ x ∈ halfBO S (per A N N') c, ∀ y ∈ halfBO S (per A N N') c, ∃ n : ℤ, coc A x y = n :=
    fun x hx y hy => coc_int_twO A hX hδ hL hc (expS_conj hS) hx hy

  have hBM : (halfBO S (per A N N') c).toAddSubgroup.relIndex (per A N N').toAddSubgroup ≠ 0 := by
    intro h0
    refine hidx (c : 𝓞 X.E) (Nat.cast_ne_zero.2 hc.ne') (AddSubgroup.relIndex_eq_zero_of_le_left ?_ h0)
    rintro _ ⟨m, hm, rfl⟩
    refine (mem_twO _ _ _ _).2 fun Q => mem_loc_self Q ?_
    change _ • (((c : 𝓞 X.E) : X.E) • m) ∈ _
    rw [show ((c : 𝓞 X.E) : X.E) = (c : X.E) from map_natCast (algebraMap (𝓞 X.E) X.E) c]
    rcases expS_cases S hS Q with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, zpow_one, inv_smul_smul₀ hc0]; exact hm
    · rw [e1, zpow_neg, inv_inv, zpow_one]; exact nat_smul_mem (nat_smul_mem hm c) c
    · rw [e1, zpow_zero, inv_one, one_smul]; exact nat_smul_mem hm c
  have hdvd := relIndex_dvd_of_le (halfBO S (per A N N') c).toAddSubgroup
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) (per A N N').toAddSubgroup inf_le_left
  set n := (halfBO S (per A N N') c).toAddSubgroup.relIndex
    ((per A N N').toAddSubgroup ⊓ (halfAO S (per A N N') c).toAddSubgroup) with hn
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hBM hdvd
  refine ⟨n, hn0, hdvd, fun x hx t ht htx R hR => ?_⟩

  obtain ⟨RA, hRA⟩ := (GlobalTheory.RepsMod.reps_facts _).1 _ _ hn0
  have hRA' := reps_map _ hinj hRA
  rw [AddSubgroup.map_inf _ _ _ hinj] at hRA'
  have hSA : IsReps (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (repsOf _ _) := repsOf_spec ⟨_, hRA'⟩
  have hcard : (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c)
      (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)).card = n := by
    rw [(GlobalTheory.RepsMod.reps_facts _).2.1 _ _ _ hSA, hn, ← AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
      AddSubgroup.map_inf _ _ _ hinj]
    rfl
  have hR' : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) _ := reps_map _ hinj hR
  have hSB : IsReps (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (repsOf _ _) :=
    repsOf_spec ⟨_, hR'⟩

  have hinv : ∀ y ∈ (halfBO S (per A N N') c).toAddSubgroup, ∀ l ∈ (per A N N').toAddSubgroup,
      l ∈ (halfBO S (per A N N') c).toAddSubgroup → Wx A (y + l) (A.e a b N N') = Wx A y (A.e a b N N') := by
    intro y hy l hl hl'
    rw [← Wx_mul A (hBB y hy l hl')]
    congr 1
    funext z
    exact hfix _ ⟨l, hl, rfl⟩ z
  have hshift : ∀ u ∈ halfBO S (per A N N') c, Wx A u (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) =
      fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    intro u hu
    rw [Wx_sum]
    funext z
    rw [sum_reps_eq (fun y => Wx A y (A.e a b N N') z) hR (reps_shift hR hu)
      (fun y hy l hl hl' => by rw [hinv y hy l hl hl']), Finset.sum_map]
    exact Finset.sum_congr rfl fun y hy => by rw [Wx_mul A (hBB u hu y (hR.1 y hy))]; rfl

  have hxi : xiS (HV A.sc) (alV A.d A.sc) (volC A.AA S N N')
      (repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c))
      (indL (BC (X.embC A.σ₀) A.δ A.AA S N N' c)) (A.e a b N N') =
      fun z => ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ)⁻¹ * (((volC A.AA S N N' : ℝ) : ℂ) / (n : ℂ)) *
        ∑ y ∈ R, Wx A y (A.e a b N N') z := by
    funext z
    have e1 : ∑ y ∈ R, Wx A y (A.e a b N N') z =
        ∑ v ∈ repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c),
          alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z := by
      rw [sum_reps_eq (fun v => alV A.d A.sc v * opU (HV A.sc) v (A.e a b N N') z) hSB hR' ?_, Finset.sum_map]
      · rfl
      · rintro _ ⟨y, hy, rfl⟩ _ ⟨l, hl, rfl⟩ ⟨l', hl', e⟩
        obtain rfl := hinj e
        rw [← map_add]
        exact congrFun (hinv y hy l' hl hl') z
    rw [e1, Finset.mul_sum, xiS, sumU]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := hSB.1 v hv
    rw [hatS_ind _ _ hSA, hcard, mul_assoc]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨n₁, h₁⟩ := hBB u hu y hy
    obtain ⟨n₂, h₂⟩ := hBB y hy u hu
    exact ((GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.2.2.2.1 y u).2
      ⟨n₁ - n₂, by rw [(GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.1, h₁, h₂]; push_cast; ring⟩

  have hlift : A.IsLift S N N' c x (A.liftW S N N' c x) :=
    Classical.epsilon_spec (p := A.IsLift S N N' c x) ⟨t, ⟨cA * c, Nat.mul_pos hcA hc, ht⟩, htx⟩
  obtain ⟨⟨c', hc', hs⟩, hsx⟩ := hlift
  set s := A.liftW S N N' c x with hs_def
  obtain ⟨hB, hcoc⟩ := two_lifts A hX hδ hL hS hc hc' (Nat.mul_pos hcA hc) hs ht (by
    intro P hP
    obtain ⟨h, hh, e⟩ := sub_mem htx hsx
    have e' : t - s = (c : X.E) • h := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (𝓞 X.E), ← sub_sub_sub_cancel_right t s x]
      exact e.symm
    rw [e', inv_smul_smul₀ hc0]
    exact (hloc P (hU P hP) h).2 (hh P hP))
  have hW : Wx A (-t) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) = Wx A (-s) (fun z => ∑ y ∈ R, Wx A y (A.e a b N N') z) := by
    conv_lhs => rw [← hshift _ hB, Wx_mul A hcoc]
    congr 1
    abel
  rw [hW]
  funext z
  have hv := volC_pos A hFG hAA S hN hN'
  have hsq : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) * ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) = (volC A.AA S N N' : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv.le]
  have hsq0 : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  have hα : alV A.d A.sc (emb A (-s)) = alV A.d A.sc (embH (X.embC A.σ₀) A.δ s) := by
    simp [emb, alV, alphaQ, Formalism.L2.Th1.H.qOf]
  have hem : emb A (-s) = -embH (X.embC A.σ₀) A.δ s := map_neg _ _
  rw [Amb.thInd, xiInd, ← hs_def, hxi, Wx]
  simp only [hα]
  rw [hem, opU, opU, ← hsq]
  field_simp
