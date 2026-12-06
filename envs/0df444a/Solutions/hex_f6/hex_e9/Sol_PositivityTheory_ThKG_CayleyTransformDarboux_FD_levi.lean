-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.FD.levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:47.882537+00:00
-- url     : https://prove2.me/submissions/712e6323-6b1b-4e7e-b77e-db3adb80e9cc

import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_1e.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
import Theorems.hex_22.hex_3b.Thm_P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267
import Theorems.hex_4c.hex_c0.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_FD_iota
import Theorems.hex_ab.hex_52.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_at_cA
import Theorems.hex_5c.hex_f9.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_at_mulVec
import Theorems.hex_89.hex_97.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_eig_vec
import Theorems.hex_71.hex_cb.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_eq_of_inf
import Theorems.hex_47.hex_0c.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exp_int
import Theorems.hex_6a.hex_60.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_gen_vec
import Theorems.hex_1d.hex_94.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_incM_map
import Theorems.hex_70.hex_ce.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_inv_at
import Theorems.hex_19.hex_4f.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_piInf_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift PositivityTheory.ThKG.Loc
open FockH1Action (Mat Ix cPair)
open Formalism.BasicNotions.TH (upq Jm)
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R S R₁ S₁ d d₁ : ℕ}
variable {B : Base F E} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {m : Emb R S R₁ S₁}
  {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ} {C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R₁ S₁) ℂ}
  {n n' : InfinitePlace F → ℂ}
theorem solution (h : FD (σ := σ) B H' m C C₁ n n') {γ : Multiplicative ℝ →* UA σ W.J} (hγ : γ ∈ Lines σ W) {Y}
    (hg : IsGen B.emb C γ Y) {γ₁ : Multiplicative ℝ →* UA σ W₁.J} (hγ₁ : γ₁ ∈ Lines σ W₁) {Y₁} (hg₁ : IsGen B.emb C₁ γ₁ Y₁)
    {l : InfinitePlace F → ℂ} (h1 : ∀ w, Y w *ᵥ m.x = l w • m.x) (h2 : ∀ w, Y w *ᵥ m.y = (-star (l w)) • m.y)
    (h3 : ∀ w, Y w * m.P = m.P * Y₁ w) (s : ℝ) (t : (AE F E)ˣ) (ht : (t : AE F E) - 1 ∈ atI F E)
    (ht' : ∀ w, piInf (B.emb w) t = Complex.exp (s * l w)) :
    IsLevi H' t (γ₁ (Multiplicative.ofAdd s)) (γ (Multiplicative.ofAdd s)) := by
  refine ⟨eig_vec h.cm hγ hg s _ _ _ _ h.hx h1 _ ht ht', eig_vec h.cm hγ hg s _ _ _ _ h.hy h2 _ ?_ fun w => ?_, ?_⟩
  · have := at_cA (σ := σ) (inv_at ht)
    rwa [map_sub, map_one] at this
  · have h3 := congrArg (piInf (B.emb w)) t.mul_inv
    rw [map_mul, ht', map_one] at h3
    rw [piInf_cA h.cm, eq_inv_of_mul_eq_one_right h3, ← Complex.exp_neg]
    refine (Complex.exp_conj _).symm.trans ?_
    simp
  · refine Matrix.ext_iff_mulVec.2 fun z => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    funext i
    refine eq_of_inf h.cm B.emb ?_ fun w => ?_
    · have a1 := at_mulVec (hγ.2 (Multiplicative.ofAdd s)) (incM F H'.ι *ᵥ z) i
      have a2 : (incM F H'.ι *ᵥ (mat (γ₁ (Multiplicative.ofAdd s)) *ᵥ z - z)) i ∈ atI F E := by
        change ∑ j, incM F H'.ι i j * (mat (γ₁ (Multiplicative.ofAdd s)) *ᵥ z - z) j ∈ _
        exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (at_mulVec (hγ₁.2 (Multiplicative.ofAdd s)) z j)
      have := sub_mem a1 a2
      rwa [Matrix.mulVec_sub, Pi.sub_apply, sub_sub_sub_cancel_right] at this
    · refine congrFun (?_ : piInf (B.emb w) ∘ _ = piInf (B.emb w) ∘ _) i
      obtain ⟨u, e1, e2⟩ := h.iota w (piInf (B.emb w) ∘ z)
      rw [map_mulVec', map_mulVec', map_mulVec', map_mulVec', incM_map, e2, gen_vec hg, e1, gen_vec hg₁,
        exp_int (B := s • Y₁ w) (by rw [Matrix.smul_mul, h3, Matrix.mul_smul]), Matrix.mulVec_mulVec _ (C w), h.hι,
        ← Matrix.mulVec_mulVec]
