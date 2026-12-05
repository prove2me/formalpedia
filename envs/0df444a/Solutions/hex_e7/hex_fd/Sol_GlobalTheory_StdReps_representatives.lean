-- Prove2me | solution 1 for GlobalTheory.StdReps.representatives
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:35.404083+00:00
-- url     : https://prove2.me/submissions/7bdbcea2-c47b-4e16-863d-99a402858b69

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_da.hex_5c.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_exists_basis_locP
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_90.hex_bd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardDeterminantUnit_representatives_of_split
import Theorems.hex_32.hex_50.Thm_GlobalTheory_StdReps_intAt_of_abv
import Theorems.hex_d4.hex_a5.Thm_GlobalTheory_StdReps_mulVec_mem
import Theorems.hex_9f.hex_3d.Thm_GlobalTheory_UnApprox_exists_seq
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_UnApprox_tendsto_abv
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
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem eventually_int {P : HeightOneSpectrum (𝓞 E)} {h : ℕ → Matrix (Fin n) (Fin n) E}
    (hh : ∀ i j, Tendsto (fun k => abv P (h k i j - (1 : Matrix (Fin n) (Fin n) E) i j)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ i j, IntAt P (h k i j) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  filter_upwards [(hh i j).eventually_le_const one_pos] with k hk
  have h1 : IntAt P ((1 : Matrix (Fin n) (Fin n) E) i j) := by
    rw [Matrix.one_apply]
    split_ifs
    · simpa using IntAt.coe P 1
    · simpa using IntAt.coe P 0
  simpa using (intAt_of_abv hk).add h1
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem Carries.eventually [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)}
    {A : Matrix (Fin n) (Fin n) E} (hA : Carries P N A) {g : ℕ → Matrix (Fin n) (Fin n) E}
    (hg : ∀ i j, Tendsto (fun k => abv P (g k i j - A i j)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Carries P N (g k) := by
  let _ : NormedField E := (abv P).toNormedField
  have hAu : IsUnit A.det := Ne.isUnit hA.1
  have t1 : Tendsto g atTop (𝓝 A) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 (hg i j)
  have tdet : Tendsto (fun k => (g k).det) atTop (𝓝 A.det) := ((continuous_id.matrix_det).tendsto _).comp t1
  have hinv : ContinuousAt Inv.inv A :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.1)
  have t2 : Tendsto (fun k => g k * A⁻¹) atTop (𝓝 1) := by
    have := t1.mul_const A⁻¹
    rwa [mul_nonsing_inv _ hAu] at this
  have t3 : Tendsto (fun k => A * (g k)⁻¹) atTop (𝓝 1) := by
    have := (hinv.tendsto.comp t1).const_mul A
    rwa [mul_nonsing_inv _ hAu] at this
  have e2 := eventually_int (P := P) (h := fun k => g k * A⁻¹) fun i j =>
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t2 i) j)
  have e3 := eventually_int (P := P) (h := fun k => A * (g k)⁻¹) fun i j =>
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t3 i) j)
  filter_upwards [e2, e3, tdet.eventually_ne hA.1] with k h2 h3 hd
  refine ⟨hd, fun x => ?_⟩
  rw [← hA.2]
  constructor
  · intro hx
    have := mulVec_mem h3 hx
    rwa [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hd), Matrix.mul_one] at this
  · intro hx
    have := mulVec_mem h2 hx
    rwa [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hAu, Matrix.mul_one] at this
end GlobalTheory.StdReps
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
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem exists_carries [StarRing E] (P : HeightOneSpectrum (𝓞 E)) {N : Submodule (𝓞 E) (Sp E n)}
    (hN : Submodule.IsLattice E N) : ∃ A, Carries P N A := by
  obtain ⟨b, hb⟩ := Formalism.BasicNotions.SkeletonIndexLemmas.exists_basis_locP P hN.fg hN.span_eq_top (n := n) (by simp)
  let f : Sp E n ≃ₗ[E] Sp E n := b.equivFun
  have h1 : gmap f (Submodule.span (𝓞 E) (Set.range b)) = stdLat E n := by
    rw [stdLat_eq_span]
    unfold gmap
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i j
    simp [f, Pi.single_apply, eq_comm]
  refine ⟨LinearMap.toMatrix' (f : Sp E n →ₗ[E] Sp E n), ?_, fun x => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact f.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec, ← hb, stdAt, ← h1, mem_localization_gmap]
    simp
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem exists_sep [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (h : P ∉ S) :
    ∃ a : 𝓞 E, (∀ Q ∈ S, a ∈ Q.asIdeal) ∧ 1 - a ∈ P.asIdeal := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert Q S _ ih =>
    rw [Finset.mem_insert, not_or] at h
    obtain ⟨a, ha, ha'⟩ := ih h.2
    obtain ⟨e, he, e', he', hee⟩ := exists_coprime h.1
    refine ⟨a * e', fun R hR => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · exact Ideal.mul_mem_left _ _ he'
      · exact Ideal.mul_mem_right _ _ (ha R hR)
    · have : 1 - a * e' = (1 - a) + a * e := by rw [← sub_eq_of_eq_add' hee.symm]; ring
      rw [this]
      exact add_mem ha' (Ideal.mul_mem_left _ _ he)
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem exists_idem {ST : Finset (HeightOneSpectrum (𝓞 E))} (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST)
    {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ ST) :
    ∃ e : ℕ → E, Tendsto (fun k => abv P (e k - 1)) atTop (𝓝 0) ∧
      (∀ Q ∈ ST, Q ≠ P → Tendsto (fun k => abv Q (e k)) atTop (𝓝 0)) ∧
      ∀ Q ∈ ST, Tendsto (fun k => abv Q (star (e k))) atTop (𝓝 0) := by
  classical
  obtain ⟨a, ha, hb⟩ := exists_sep P (ST.erase P ∪ ST.image conjPrime₂) (by
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or]
    exact ⟨fun h => h.1 rfl, fun ⟨Q, hQ, h⟩ => hST Q hQ P hP h.symm⟩)
  have hc : IsCoprime a (1 - a) := ⟨1, 1, by ring⟩
  choose x y hxy using fun k : ℕ => (hc.pow : IsCoprime (a ^ k) ((1 - a) ^ k))
  refine ⟨fun k => ((x k * a ^ k : 𝓞 E) : E), ?_, fun Q hQ hne => ?_, fun Q hQ => ?_⟩
  · refine (GlobalTheory.UnApprox.tendsto_abv hb fun k => -y k).congr fun k => ?_
    congr 1
    have : -y k * (1 - a) ^ k = x k * a ^ k - 1 := by linear_combination -hxy k
    rw [this]
    push_cast
    rfl
  · exact GlobalTheory.UnApprox.tendsto_abv (ha Q (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hQ⟩))) x
  · have h1 : cO E a ∈ Q.asIdeal :=
      (mem_conjP Q a).1 (ha _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)))
    refine (GlobalTheory.UnApprox.tendsto_abv h1 fun k => cO E (x k)).congr fun k => ?_
    congr 1
    rw [← map_pow, ← map_mul]
    rfl
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
omit [StarRing E]
theorem tendsto_comb {ST : Finset (HeightOneSpectrum (𝓞 E))} (e : ST → ℕ → E) (Q : ST)
    (h1 : Tendsto (fun k => abv Q.1 (e Q k - 1)) atTop (𝓝 0))
    (h0 : ∀ P : ST, P ≠ Q → Tendsto (fun k => abv Q.1 (e P k)) atTop (𝓝 0)) (c : ST → E) :
    Tendsto (fun k => abv Q.1 (∑ P, e P k * c P - c Q)) atTop (𝓝 0) := by
  classical
  let _ : NormedField E := (abv Q.1).toNormedField
  have t : Tendsto (fun k => ∑ P, e P k * c P) atTop (𝓝 (∑ P, (if P = Q then 1 else 0) * c P)) := by
    refine tendsto_finsetSum _ fun P _ => Tendsto.mul_const _ ?_
    split_ifs with h
    · subst h
      exact tendsto_iff_norm_sub_tendsto_zero.2 h1
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (h0 P h)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at t
  exact tendsto_iff_norm_sub_tendsto_zero.1 t
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem exists_unitary_carries {ST : Finset (HeightOneSpectrum (𝓞 E))} (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST)
    {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    ∃ g : Matrix (Fin n) (Fin n) E, gᴴ * g = 1 ∧ ∀ P ∈ ST, Carries P N g := by
  classical
  choose e he1 he0 hes using fun P : ST => exists_idem hST P.2
  have he0' : ∀ Q P : ST, P ≠ Q → Tendsto (fun k => abv Q.1 (e P k)) atTop (𝓝 0) :=
    fun Q P h => he0 P Q.1 Q.2 fun h' => h (Subtype.ext h'.symm)
  choose A hA using fun P : ST => exists_carries P.1 hN
  have ev1 : ∀ᶠ k in atTop, ∀ Q : ST, Carries Q.1 N (∑ P, e P k • A P) := by
    refine eventually_all.2 fun Q => (hA Q).eventually fun i j => ?_
    simpa [Matrix.sum_apply] using tendsto_comb e Q (he1 Q) (he0' Q) fun P => A P i j
  obtain ⟨k0, hk0⟩ := ev1.exists
  obtain ⟨g, hg, hlim⟩ := GlobalTheory.UnApprox.exists_seq (G := (1 : Matrix (Fin n) (Fin n) E)) conjTranspose_one (by simp)
    (∑ P, e P k0 • A P) (fun k => ∑ P, e P k)
  have ev2 : ∀ᶠ k in atTop, ∀ Q : ST, Carries Q.1 N (g k) := by
    refine eventually_all.2 fun Q => (hk0 Q).eventually (hlim _ ?_ ?_)
    · simpa using tendsto_comb e Q (he1 Q) (he0' Q) fun _ => 1
    · let _ : NormedField E := (abv Q.1).toNormedField
      have t : Tendsto (fun k => ∑ P, star (e P k)) atTop (𝓝 (∑ _P : ST, (0 : E))) :=
        tendsto_finsetSum _ fun P _ => tendsto_zero_iff_norm_tendsto_zero.2 (hes P Q.1 Q.2)
      rw [Finset.sum_const_zero] at t
      simp only [star_sum]
      exact tendsto_zero_iff_norm_tendsto_zero.1 t
  obtain ⟨k, hk⟩ := ev2.exists
  refine ⟨g k, ?_, fun P hP => hk ⟨P, hP⟩⟩
  have := hg k
  rw [Matrix.mul_one] at this
  exact mul_eq_one_comm.1 this
end GlobalTheory.StdReps
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem representativesSplit : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.RepresentativesSplit := by
  intro E _ _ _ n ST SG hST d
  obtain ⟨g, hg, hc⟩ := exists_unitary_carries hST d.2.lat
  let f : Sp E n ≃ₗ[E] Sp E n := Matrix.toLin'OfInv (M := gᴴ) (M' := g) hg (mul_eq_one_comm.1 hg)
  have hf : ∀ x, f x = g *ᵥ x := fun x => rfl
  have hU : f ∈ UF E n := by
    intro x y
    rw [hf, hf, hStd_apply, hStd_apply]
    change star (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = star x ⬝ᵥ y
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hg, one_mulVec]
  refine ⟨⟨f, hU⟩, fun P hP => ?_⟩
  ext x
  change x ∈ localization₂ P.asIdeal (gmap f d.1.N) ↔ _
  rw [mem_localization_gmap, ← (hc P hP).2, ← hf, LinearEquiv.apply_symm_apply]
end GlobalTheory.StdReps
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
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.Representatives := by
  exact GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.representatives_of_split representativesSplit
