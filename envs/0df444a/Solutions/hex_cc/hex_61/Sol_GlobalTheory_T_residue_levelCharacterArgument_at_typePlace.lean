-- Prove2me | solution 1 for GlobalTheory.T.residue_levelCharacterArgument_at_typePlace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:57:39.986271+00:00
-- url     : https://prove2.me/submissions/6a87aa3e-63ff-44b9-a9b4-17d6ad404fc6

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlaceStatement
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_f1.hex_5e.Thm_GlobalTheory_SeeConjRead_places_over_g
import Theorems.hex_d2.hex_ac.Thm_GlobalTheory_SeeMatchOnto_Lf_eq
import Theorems.hex_7b.hex_49.Thm_GlobalTheory_SeeResAt_flagV_apply
import Theorems.hex_4c.hex_30.Thm_GlobalTheory_SeeResAt_flagV_b
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_SeeResAt_flagV_e
import Theorems.hex_7f.hex_56.Thm_GlobalTheory_SeeResAt_hT_eq
import Theorems.hex_6c.hex_a6.Thm_GlobalTheory_SeeResAt_lin_mulVec
import Theorems.hex_d9.hex_d1.Thm_GlobalTheory_SeeResAt_resOf_add
import Theorems.hex_1a.hex_94.Thm_GlobalTheory_SeeResAt_resOf_coe
import Theorems.hex_e8.hex_7a.Thm_GlobalTheory_SeeResAt_resOf_mul
import Theorems.hex_68.hex_3e.Thm_GlobalTheory_SeeResAt_resOf_of_cong
import Theorems.hex_55.hex_79.Thm_GlobalTheory_SeeResAt_resOf_of_mem
import Theorems.hex_76.hex_30.Thm_GlobalTheory_SeeResAt_resOf_one
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_SeeResAt_resOf_sum
import Theorems.hex_fc.hex_d7.Thm_GlobalTheory_SeeResAt_resOf_zero
import Theorems.hex_9a.hex_99.Thm_GlobalTheory_SeeResAt_resS_of_cpt
import Theorems.hex_df.hex_e5.Thm_GlobalTheory_SeeResAt_restrictedBlock_self_apply
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_SeeResAt_sum_symEdge
import Theorems.hex_31.hex_fa.Thm_GlobalTheory_SeeResAt_transport
import Theorems.hex_08.hex_63.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Z_sig
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left
import Theorems.hex_58.hex_c1.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_symm
import Theorems.hex_5b.hex_b5.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hL_apply
import Theorems.hex_8d.hex_40.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_sigA
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
namespace GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
section Ring
variable {A κ : Type} [CommRing A] [CommRing κ] {S : Subring A} (π : S →+* κ)
theorem resOf_frame {n : ℕ} (φ : (Fin n → A) →ₗ[A] A) (β : GL (Fin n) A)
    (hφ : ∀ v : Fin n → A, (∀ i, ((β⁻¹).val *ᵥ v) i ∈ S) → φ v ∈ S) (w : Fin n → Fin n → A)
    (hw : ∀ i j, ∃ hm : ((β⁻¹).val *ᵥ w j) i ∈ S, π ⟨_, hm⟩ = if i = j then 1 else 0)
    (y : Matrix (Fin n) (Fin n) S) (j : Fin n) :
    resOf π (φ ((β.val * y.map S.subtype * (β⁻¹).val) *ᵥ w j)) = ∑ l, resOf π (φ (w l)) * π (y l j) := by
  have hc : ∀ l, φ (β.val *ᵥ Pi.single l 1) ∈ S := fun l => hφ _ fun i => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have key : ∀ v : Fin n → A, (∀ i, v i ∈ S) →
      resOf π (φ (β.val *ᵥ v)) = ∑ l, resOf π (φ (β.val *ᵥ Pi.single l 1)) * resOf π (v l) := by
    intro v hv
    rw [lin_mulVec, resOf_sum π _ _ fun l => mul_mem (hc l) (hv l)]
    exact Finset.sum_congr rfl fun l _ => resOf_mul π (hc l) (hv l)
  have hm : ∀ j i, ((β⁻¹).val *ᵥ w j) i ∈ S := fun j i => (hw i j).1
  have hr : ∀ j i, resOf π (((β⁻¹).val *ᵥ w j) i) = if i = j then 1 else 0 := fun j i => by
    rw [resOf_of_mem π (hm j i)]; exact (hw i j).2
  have hwl : ∀ l, resOf π (φ (w l)) = resOf π (φ (β.val *ᵥ Pi.single l 1)) := by
    intro l
    have e : w l = β.val *ᵥ ((β⁻¹).val *ᵥ w l) := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    conv_lhs => rw [e]
    rw [key _ (hm l)]
    simp only [hr]
    simp
  have hy : ∀ l, (y.map S.subtype *ᵥ ((β⁻¹).val *ᵥ w j)) l = ∑ m, (y l m : A) * ((β⁻¹).val *ᵥ w j) m := fun l => rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    key _ fun l => by rw [hy]; exact sum_mem fun m _ => mul_mem (y l m).2 (hm j m)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hwl, hy, resOf_sum π _ _ fun m => mul_mem (y l m).2 (hm j m)]
  congr 1
  rw [Finset.sum_congr rfl fun m _ => resOf_mul π (y l m).2 (hm j m)]
  simp only [hr, resOf_coe]
  simp
end Ring
end GlobalTheory.SeeResAt
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
namespace GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
section Core
open Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence
open scoped TensorProduct
theorem core (I : AutInst) {κ : Type} [CommRing κ] (π : IntAf I.F I.E →+* κ) {g : ℕ} (hg : (g : κ) = 0)
    {ρ k r : ℕ} (hn : I.n = r) (hle : r ≤ I.n) (hr : ρ + k < r)
    (e f : Fin ρ → VA I) (z : VA I) (b bd : Fin k → VA I) (ew : I.E ⊗[I.F] Af I.F)
    (hint : (∀ a, e a ∈ I.Lf ∧ f a ∈ I.Lf) ∧ z ∈ I.Lf ∧ ∀ i, b i ∈ I.Lf ∧ bd i ∈ I.Lf)
    (hgram : ∀ a c, ZMod' I g (hA I (e a) (e c)) ∧ ZMod' I g (hA I (f a) (f c)) ∧
      ZMod' I g (hA I (e a) (f c) - if a = c then 1 else 0))
    (hz : ∀ a, ZMod' I g (hA I (e a) z) ∧ ZMod' I g (hA I (f a) z))
    (hW : ∀ i, ZMod' I g (hA I z (b i)) ∧ ZMod' I g (hA I z (bd i)) ∧
      ∀ a, ZMod' I g (hA I (e a) (b i)) ∧ ZMod' I g (hA I (f a) (b i)) ∧
        ZMod' I g (hA I (e a) (bd i)) ∧ ZMod' I g (hA I (f a) (bd i)))
    (hew : ew ∈ IntAf I.F I.E) (hbd : ∀ i, bd i = sigA I ew • bd i)
    (hdual : ∀ i j, ZMod' I g (hA I (bd i) (b j) - if i = j then ew else 0))
    (s : Bool) (hs1 : s = true → π ⟨ew, hew⟩ = 1) (hs0 : s = false → π ⟨ew, hew⟩ = 0)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) (hβ : ∀ x, x ∈ I.Lf ↔ ∀ i, ((β⁻¹).val *ᵥ x) i ∈ IntAf I.F I.E)
    (w : Fin I.n → VA I)
    (hw1 : s = true → w = flagV ρ k I.n e f b z) (hw0 : s = false → w = flagV ρ k I.n e f (fun i => bd (Fin.rev i)) z)
    (hred : ∀ i j, ∃ hm : ((β⁻¹).val *ᵥ w j) i ∈ IntAf I.F I.E, π ⟨_, hm⟩ = if i = j then 1 else 0)
    (y : GL (Fin I.n) (IntAf I.F I.E)) (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F))
    (hM : M = β.val * y.val.map (IntAf I.F I.E).subtype * (β⁻¹).val) :
    resOf π ((∑ a, hA I (f a) (M *ᵥ nxt e z a)) +
      ∑ i : Fin k, if hi : i.1 + 1 < k then hA I (bd i) (M *ᵥ b ⟨i.1 + 1, hi⟩) else 0) =
    ∑ i : Fin r, ∑ j : Fin r, if symEdge ρ k i j then ((wA ρ k s i j : ℤ) : κ) *
      (upperLeftBlock hle (Formalism.UG.bc π y)).val i j else 0 := by
  subst hn
  refine Eq.trans ?_ (sum_symEdge hr s fun i j => (upperLeftBlock hle (Formalism.UG.bc π y)).val i j).symm
  simp only [restrictedBlock_self_apply]
  have hML : ∀ v ∈ I.Lf, M *ᵥ v ∈ I.Lf := by
    intro v hv
    rw [hβ] at hv ⊢
    intro i
    rw [hM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun m _ => Subring.mul_mem _ (y.val i m).2 (hv m)
  have hnx : ∀ a, nxt e z a ∈ I.Lf := fun a => by
    unfold nxt
    split_ifs
    · exact (hint.1 _).1
    · exact hint.2.1
  have Z0 : ∀ {x}, ZMod' I g x → resOf π x = 0 := fun {x} hx => by
    rw [← resOf_zero π]
    exact resOf_of_cong π hg (zero_mem _) (by rw [sub_zero]; exact hx)
  have Z0' : ∀ {u v}, ZMod' I g (hA I u v) → resOf π (hA I v u) = 0 := fun {u v} hx => by
    rw [hA_symm]; exact Z0 (Z_sig I g hx)
  have hA0 : ∀ u, resOf π (hA I u 0) = 0 := fun u => by
    rw [← hL_apply, map_zero, resOf_zero]
  have gen : ∀ u ∈ I.Lf, ∀ p : Fin I.n, (∀ l, resOf π (hA I u (w l)) = if l.1 = p.1 then 1 else 0) →
      ∀ j, resOf π (hA I u (M *ᵥ w j)) = (Formalism.UG.bc π y).val p j := by
    intro u hu p hp j
    have := resOf_frame π (hL I u) β (fun v hv => hA_int I hu ((hβ v).2 hv)) w hred y.val j
    rw [← hM] at this
    simp only [hL_apply, hp, Fin.val_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    exact this
  have hfe : ∀ a c, resOf π (hA I (f a) (e c)) = if c.1 = a.1 then 1 else 0 := by
    intro a c
    have h1 := Z_sig I g (hgram c a).2.2
    rw [map_sub, ← hA_symm] at h1
    by_cases hca : c = a
    · rw [if_pos hca, map_one] at h1
      rw [if_pos (congrArg Fin.val hca), ← resOf_one π]
      exact resOf_of_cong π hg (one_mem _) h1
    · rw [if_neg hca, map_zero, sub_zero] at h1
      rw [if_neg fun h => hca (Fin.ext h)]
      exact Z0 h1
  have hF : ∀ a l, resOf π (hA I (f a) (w l)) = if l.1 = a.1 then 1 else 0 := by
    intro a l
    have ha := a.2
    have key : ∀ b' : Fin k → VA I, (∀ i, resOf π (hA I (f a) (b' i)) = 0) →
        resOf π (hA I (f a) (flagV ρ k I.n e f b' z l)) = if l.1 = a.1 then 1 else 0 := fun b' hb' =>
      flagV_apply (fun v => resOf π (hA I (f a) v)) e f b' z (fun m => if m = a.1 then 1 else 0) (hA0 _) (hfe a)
        (fun i => by rw [hb', if_neg (by omega)]) (Z0 (hz a).2) (fun c => Z0 (hgram a c).2.1)
        (fun m hm => if_neg (by omega)) l
    cases s
    · rw [hw0 rfl]; exact key _ fun i => Z0 ((hW _).2.2 a).2.2.2
    · rw [hw1 rfl]; exact key _ fun i => Z0 ((hW _).2.2 a).2.1
  have hwe : ∀ a : Fin ρ, nxt e z a = w ⟨nxtPos ρ k a.1, (nxtPos_le ρ k a.1).trans_lt hr⟩ := by
    intro a
    cases s
    · rw [hw0 rfl]; exact (flagV_e _ _ _ _ a _ rfl).symm
    · rw [hw1 rfl]; exact (flagV_e _ _ _ _ a _ rfl).symm
  have m1 : ∀ a, hA I (f a) (M *ᵥ nxt e z a) ∈ IntAf I.F I.E := fun a => hA_int I (hint.1 a).2 (hML _ (hnx a))
  have m2 : ∀ i : Fin k, (if hi : i.1 + 1 < k then hA I (bd i) (M *ᵥ b ⟨i.1 + 1, hi⟩) else 0) ∈ IntAf I.F I.E := by
    intro i
    split_ifs
    · exact hA_int I (hint.2.2 i).2 (hML _ (hint.2.2 _).1)
    · exact zero_mem _
  rw [resOf_add π (sum_mem fun a _ => m1 a) (sum_mem fun i _ => m2 i), resOf_sum π _ _ m1, resOf_sum π _ _ m2]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hwe a]
    exact gen _ (hint.1 a).2 ⟨a.1, by have := a.2; omega⟩ (hF a) _
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi' := i.2
    by_cases hi : i.1 + 1 < k
    · rw [dif_pos hi, if_pos hi]
      cases s
      · rw [hbd i, hA_smul_left, sigA_sigA,
          resOf_mul π hew (hA_int I (hint.2.2 i).2 (hML _ (hint.2.2 _).1)), resOf_of_mem π hew, hs0 rfl, zero_mul]
        simp
      · rw [if_pos rfl]
        have hb : b ⟨i.1 + 1, hi⟩ = w ⟨ρ + i.1 + 1, by omega⟩ := by
          rw [hw1 rfl]; exact (flagV_b _ _ _ _ _ _ rfl).symm
        rw [hb]
        refine gen _ (hint.2.2 i).2 ⟨ρ + i.1, by omega⟩ (fun l => ?_) _
        rw [hw1 rfl]
        refine flagV_apply (fun v => resOf π (hA I (bd i) v)) e f b z (fun m => if m = ρ + i.1 then 1 else 0) (hA0 _)
          (fun a => ?_) (fun j => ?_) (Z0' (hW i).2.1) (fun c => Z0' ((hW i).2.2 c).2.2.2)
          (fun m hm => if_neg (by omega)) l
        · have := a.2
          rw [if_neg (by omega)]
          exact Z0' ((hW i).2.2 a).2.2.1
        · have h1 := hdual i j
          by_cases hij : i = j
          · rw [if_pos hij] at h1
            rw [if_pos (by rw [hij]), ← hs1 rfl, ← resOf_of_mem π hew]
            exact resOf_of_cong π hg hew h1
          · rw [if_neg hij, sub_zero] at h1
            rw [if_neg fun h => hij (Fin.ext (by omega))]
            exact Z0 h1
    · rw [dif_neg hi, if_neg hi, resOf_zero]
end Core
end GlobalTheory.SeeResAt
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
namespace GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
open Formalism.L2.SG.HidaSetting
theorem resT_argT : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → ∀ β : GL (Fin (Yc D 0).rank) (EAf D), IsFrame β (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0) → (∀ PP ∈ R.Pg, RedIs β PP (flagAt X h PP)) → ∀ PP ∈ R.Pg, ∀ κ : GA D (Yc D 0), finE (Yc D 0) κ ∈ St β → GlobalTheory.SeeConjChar.resT PP (GlobalTheory.SeeConjChar.argT X h (finE (Yc D 0) κ)) = ∑ i, ∑ j, if symEdge D.R.rS D.R.k i j then ((GlobalTheory.SeeConjChar.wA D.R.rS D.R.k (GlobalTheory.SeeConjChar.sideAt X h PP) i j : ℤ) : kP PP) * ((upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP (finE (Yc D 0) κ)) : GL (Fin D.R.r) (kP PP)).val i j) else 0 := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hLev _ β hF hred PP hPP κ hκ
  obtain ⟨y, hy⟩ := hκ
  rw [← hy, redFn_frGL]
  have hg : ((X.B.g : ℕ) : kP PP) = 0 := by
    rw [X.g_eq, ← map_natCast (Ideal.Quotient.mk PP.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact (places_over_g R hLev).1 PP hPP
  have hn : (Formalism.L2.SG.InstExistsPf.instOf D).n = D.R.r := h ▸ X.n_eq
  have hr : D.R.rS + D.R.k < D.R.r := by
    have := D.R.two_le_m
    unfold Ranks.r Ranks.rS
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := transport h (fun I e f z b bd ew =>
    ((∀ a, e a ∈ I.Lf ∧ f a ∈ I.Lf) ∧ z ∈ I.Lf ∧ ∀ i, b i ∈ I.Lf ∧ bd i ∈ I.Lf) ∧
    (∀ a c, ZMod' I X.B.g (hA I (e a) (e c)) ∧ ZMod' I X.B.g (hA I (f a) (f c)) ∧
      ZMod' I X.B.g (hA I (e a) (f c) - if a = c then 1 else 0)) ∧
    (∀ a, ZMod' I X.B.g (hA I (e a) z) ∧ ZMod' I X.B.g (hA I (f a) z)) ∧
    (∀ i, ZMod' I X.B.g (hA I z (b i)) ∧ ZMod' I X.B.g (hA I z (bd i)) ∧
      ∀ a, ZMod' I X.B.g (hA I (e a) (b i)) ∧ ZMod' I X.B.g (hA I (f a) (b i)) ∧
        ZMod' I X.B.g (hA I (e a) (bd i)) ∧ ZMod' I X.B.g (hA I (f a) (bd i))) ∧
    ew ∈ IntAf I.F I.E ∧ (∀ i, bd i = sigA I ew • bd i) ∧
    (∀ i j, ZMod' I X.B.g (hA I (bd i) (b j) - if i = j then ew else 0)) ∧ ew * ew = ew)
    X.e0 X.f0 X.z0 X.bw X.bwd X.ew
    ⟨X.vectorsInLattice, X.gramIntegral, X.formsAtZero.2, X.weightVectorsIntegral, X.ew_int, X.bwd_w, X.bw_dual, X.ew_idem⟩
  have hc := resS_of_cpt (D := D) PP (c := ewT X h) h5 h8
  have hβ : ∀ x, x ∈ (Formalism.L2.SG.InstExistsPf.instOf D).Lf ↔ ∀ i, ((β⁻¹).val *ᵥ x) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    intro x
    rw [GlobalTheory.SeeMatchOnto.Lf_eq]
    exact hF x
  have main := core (Formalism.L2.SG.InstExistsPf.instOf D) (resS D.host.F PP) hg hn (r_le_Y (D := D) 0) hr
    (e0T X h) (f0T X h) (z0T X h) (bwT X h) (bwdT X h) (ewT X h) h1 h2 h3 h4 h5 h6 h7 (sideAt X h PP)
    (fun hs => hc.1 (of_decide_eq_true hs)) (fun hs => hc.2 (of_decide_eq_false hs)) β hβ (flagAt X h PP)
    (fun hs => if_pos (of_decide_eq_true hs)) (fun hs => if_neg (of_decide_eq_false hs)) (hred PP hPP) y
    (frGL β y).val rfl
  unfold argT
  simp only [hT_eq]
  exact main
end GlobalTheory.SeeResAt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → ∀ β : GL (Fin (Yc D 0).rank) (EAf D), IsFrame β (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0) → (∀ PP ∈ R.Pg, RedIs β PP (flagAt X h PP)) → ∀ PP ∈ R.Pg, ∀ κ : GA D (Yc D 0), finE (Yc D 0) κ ∈ St β → GlobalTheory.SeeConjChar.resT PP (GlobalTheory.SeeConjChar.argT X h (finE (Yc D 0) κ)) = ∑ i, ∑ j, if symEdge D.R.rS D.R.k i j then ((GlobalTheory.SeeConjChar.wA D.R.rS D.R.k (GlobalTheory.SeeConjChar.sideAt X h PP) i j : ℤ) : kP PP) * ((upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP (finE (Yc D 0) κ)) : GL (Fin D.R.r) (kP PP)).val i j) else 0 := by
  first | exact @GlobalTheory.SeeResAt.resT_argT | exact GlobalTheory.SeeResAt.resT_argT | (intros; apply GlobalTheory.SeeResAt.resT_argT <;> assumption)
