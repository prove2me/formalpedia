-- Prove2me | solution 1 for GlobalTheory.Fc.R0.classCountBound_all_classes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:30.164714+00:00
-- url     : https://prove2.me/submissions/95d06a0f-86fe-45e6-912c-7f49cc056db2

import Mathlib
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScaleOneLeA
import Definitions.hex_48.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberClosed
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_fa.hex_36.Thm_GlobalTheory_AdelicUnimod_map_mul_right_eq
import Theorems.hex_32.hex_8a.Thm_GlobalTheory_ColClassNumber_classNumber_of_index
import Theorems.hex_3e.hex_5b.Thm_GlobalTheory_CongIndex_relIndex_congPre
import Theorems.hex_80.hex_e5.Thm_GlobalTheory_HeckeDual_modular_eq_one
import Theorems.hex_20.hex_6f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeLevel_indexKU_iff
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_LatticeStabLocal_mem_levelAfL_iff
import Theorems.hex_50.hex_16.Thm_GlobalTheory_LevelIndex_card_residue
import Theorems.hex_31.hex_07.Thm_GlobalTheory_LevelIndex_congPre_le
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_LevelIndex_exists_glue
import Theorems.hex_34.hex_34.Thm_GlobalTheory_LevelIndex_local_level_relIndex_at_level_prime_selfDual
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelIndex_map_conj_level
import Theorems.hex_22.hex_72.Thm_GlobalTheory_LevelIndex_map_conj_pull
import Theorems.hex_8c.hex_e1.Thm_GlobalTheory_LevelIndex_mem_pull
import Theorems.hex_59.hex_7b.Thm_GlobalTheory_LevelIndex_mul_inv_mem_UJ
import Theorems.hex_1f.hex_02.Thm_GlobalTheory_LevelIndex_not_mem_both
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_LevelIndex_prod_over
import Theorems.hex_85.hex_80.Thm_GlobalTheory_LevelIndex_pull_mono
import Theorems.hex_a2.hex_8b.Thm_GlobalTheory_LevelIndex_relIndex_eq_of_symm
import Theorems.hex_27.hex_3c.Thm_GlobalTheory_LevelIndex_relIndex_pull
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_OverCompare_existsUnique_upts
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_OverCompare_gram_matrix_det_unit
import Theorems.hex_03.hex_35.Thm_GlobalTheory_OverCompare_overLattice_iff_selfDualOverBase
import Theorems.hex_c8.hex_ab.Thm_GlobalTheory_OverLat_overLattice
import Theorems.hex_e4.hex_3a.Thm_GlobalTheory_SelfDualFrame_exists_frame
import Theorems.hex_24.hex_39.Thm_GlobalTheory_StabConjIndex_exists_toGL
import Theorems.hex_c5.hex_b8.Thm_GlobalTheory_StabConjIndex_mem_UPts_swap
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_StabConjIndex_swap_tmul
import Theorems.hex_d5.hex_10.Thm_GlobalTheory_StabConjIndex_toGL_injective
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_T_selfDualLattice_over_columnBaseLattice
import Theorems.hex_f2.hex_02.Thm_GlobalTheory_UniIndexPrime_index_upperUni
import Theorems.hex_54.hex_5b.Thm_GlobalTheory_mem_intV_iff_of_splitting
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_relIndex_eq_prod_local
import Theorems.hex_97.hex_6e.Thm_GlobalTheory_ringEquiv_adicCompletion_mem_integers_iff
import Theorems.hex_22.hex_a0.Thm_GlobalTheory_split_stabGL_iff_mem_range
import Theorems.hex_f3.hex_6b.Thm_P2M_GlobalTheory_BaseModule_relIndex_mul_measure__1c8eb3af4fe8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
section Places
variable {F : Type} [Field F] [NumberField F]
end Places
end GlobalTheory.LevelIndex
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
end
end
section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
namespace GlobalTheory.StabConjIndex
section Transport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
theorem swap_mem_int (y : v.adicCompletion F ⊗[F] E) : y ∈ GlobalTheory.AdelicU.intLoc F E v ↔
    swap v y ∈ tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring := by
  constructor
  · refine GlobalTheory.AdelicU.intLoc_induction (p := fun y => swap v y ∈
      tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) (fun a ha x => ?_)
      (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
      (fun y hy => by rw [map_neg]; exact neg_mem hy)
    have : swap v (a ⊗ₜ[F] (x : E)) = ((x : E) ⊗ₜ[F] (1 : v.adicCompletion F)) * ((1 : E) ⊗ₜ[F] a) := by
      rw [swap_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨⟨x, x, rfl⟩, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩))
  · intro h
    have : tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring ≤
        (GlobalTheory.AdelicU.intLoc F E v).comap (swap (E := E) v).symm.toRingHom := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨⟨_, x, rfl⟩, rfl⟩ | ⟨⟨a, ha⟩, rfl⟩)
      · exact GlobalTheory.AdelicU.tmul_mem_intLoc (one_mem _) x
      · exact GlobalTheory.AdelicU.tmul_mem_intLoc ha 1
    simpa using this h
end Transport
end GlobalTheory.StabConjIndex
end
section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
namespace GlobalTheory.StabConjIndex
section Transport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
theorem swap_mem_lat (N : Submodule (𝓞 E) (Fin n → E)) (y : Fin n → v.adicCompletion F ⊗[F] E) :
    y ∈ GlobalTheory.AdelicU.latLoc F N v ↔ (fun i => swap v (y i)) ∈ latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) N := by
  constructor
  · refine GlobalTheory.AdelicU.latLoc_induction (p := fun y => (fun i => swap v (y i)) ∈ latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) N)
      (fun a ha x hx => ?_) ?_ (fun y z hy hz => ?_) (fun y hy => ?_)
    · have h := Submodule.smul_mem (latS (F := F) (v.adicCompletion F)
        (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) N)
        ⟨(1 : E) ⊗ₜ[F] a, Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)⟩ (Submodule.subset_span ⟨x, hx, rfl⟩)
      convert h using 1
      funext i
      change x i ⊗ₜ[F] a = ((1 : E) ⊗ₜ[F] a) * (x i ⊗ₜ[F] (1 : v.adicCompletion F))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    · convert Submodule.zero_mem _ using 1
      funext i
      exact map_zero _
    · convert add_mem hy hz using 1
      funext i
      exact map_add _ _ _
    · convert neg_mem hy using 1
      funext i
      exact map_neg _ _
  · intro h
    have : ∀ z ∈ latS (F := F) (v.adicCompletion F)
        (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) N,
        (fun i => (swap v).symm (z i)) ∈ GlobalTheory.AdelicU.latLoc F N v := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        exact GlobalTheory.AdelicU.tmul_mem_latLoc (one_mem _) hx
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        exact map_zero _
      | add y z _ _ hy hz =>
        convert add_mem hy hz using 1
        funext i
        exact map_add _ _ _
      | smul c y _ hy =>
        have := (GlobalTheory.AdelicU.latLoc F N v).smul_mem
          ⟨(swap v).symm c.1, (swap_mem_int v _).2 (by simpa using c.2)⟩ hy
        convert this using 1
        funext i
        exact map_mul (swap v).symm c.1 (y i)
    simpa using this _ h
end Transport
end GlobalTheory.StabConjIndex
end
section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
namespace GlobalTheory.StabConjIndex
section Transport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
theorem map_stabLoc (N : Submodule (𝓞 E) (Fin n → E)) :
    (GlobalTheory.AdelicU.stabLoc σ J N v).map (toGL σ J v) = levelVL σ J v N := by
  have key : ∀ g, g ∈ GlobalTheory.AdelicU.stabLoc σ J N v ↔ toGL σ J v g ∈ stabGL (latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) N) := fun g => by
    have hm : ∀ y : Fin n → v.adicCompletion F ⊗[F] E,
        (fun i => swap v (((GlobalTheory.AdelicU.matHom _ σ J g).1 *ᵥ y) i)) =
          (toGL σ J v g).1 *ᵥ fun i => swap v (y i) := fun y =>
      funext fun i => RingHom.map_mulVec (swap (E := E) v).toRingHom _ y i
    rw [GlobalTheory.AdelicU.mem_stabLoc]
    simp only [swap_mem_lat, hm]
    refine ⟨fun h x => ?_, fun h y => h _⟩
    simpa using h fun i => (swap v).symm (x i)
  ext γ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(mem_UPts_swap σ J v _).2 g.2, (key g).1 hg⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨g, rfl⟩ := exists_toGL σ J v h1
    exact ⟨g, (key g).2 h2, rfl⟩
end Transport
end GlobalTheory.StabConjIndex
end
section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
namespace GlobalTheory.StabConjIndex
theorem relIndex_conj_comm {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (hmod : ∀ h : H, Measure.modularCharacter h = 1) (K : Subgroup H) (ho : IsOpen (K : Set H))
    (hc : IsCompact (K : Set H)) (g : H) :
    (K.map (MulAut.conj g).toMonoidHom).relIndex K = K.relIndex (K.map (MulAut.conj g).toMonoidHom) := by
  set K' := K.map (MulAut.conj g).toMonoidHom with hK'
  let μ : Measure H := Measure.haar
  haveI : μ.IsMulRightInvariant := ⟨fun g => by
    rw [GlobalTheory.AdelicUnimod.map_mul_right_eq, hmod, one_smul]⟩
  have e : (K' : Set H) = (fun x => g⁻¹ * x) ⁻¹' ((fun x => x * g) ⁻¹' (K : Set H)) := by
    ext x
    simp only [hK', SetLike.mem_coe, Set.mem_preimage, Subgroup.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [mul_assoc] using hk
    · intro h
      exact ⟨_, h, by simp [mul_assoc]⟩
  have ho' : IsOpen (K' : Set H) := by
    rw [e]
    exact (ho.preimage (continuous_mul_const g)).preimage (continuous_const_mul g⁻¹)
  have hc' : IsCompact (K' : Set H) := by
    rw [hK', Subgroup.coe_map]
    exact hc.image (f := fun x => g * x * g⁻¹) (by fun_prop)
  have hμ : μ K' = μ K := by rw [e, measure_preimage_mul, measure_preimage_mul_right]
  have hoi : IsOpen ((K ⊓ K' : Subgroup H) : Set H) := ho.inter ho'
  have key : ∀ L : Subgroup H, IsCompact (L : Set H) → K ⊓ K' ≤ L →
      ((K ⊓ K').relIndex L : ENNReal) * μ (K ⊓ K' : Subgroup H) = μ L := fun L hL hle => by
    haveI : CompactSpace L := isCompact_iff_compactSpace.1 hL
    haveI : Finite (L ⧸ (K ⊓ K').subgroupOf L) :=
      Subgroup.quotient_finite_of_isOpen _ (hoi.preimage continuous_subtype_val)
    haveI : ((K ⊓ K').subgroupOf L).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact GlobalTheory.BaseModule.relIndex_mul_measure' _ _ hle hoi.measurableSet μ
  have h1 := key K hc inf_le_left
  have h2 := key K' hc' inf_le_right
  rw [Subgroup.inf_relIndex_left] at h1
  rw [Subgroup.inf_relIndex_right, hμ, ← h1] at h2
  have h0 : μ (K ⊓ K' : Subgroup H) ≠ 0 := (hoi.measure_pos μ ⟨1, one_mem _⟩).ne'
  have ht : μ (K ⊓ K' : Subgroup H) ≠ ⊤ :=
    ((measure_mono (show ((K ⊓ K' : Subgroup H) : Set H) ⊆ K from inf_le_left (a := K))).trans_lt
      hc.measure_lt_top).ne
  exact_mod_cast ((ENNReal.mul_left_inj h0 ht).1 h2).symm
end GlobalTheory.StabConjIndex
end
section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
namespace GlobalTheory.StabConjIndex
theorem relIndex_conj_levelVL : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (hc.sig : E →+* E) J → IsUnit J.det → ∀ (N : Submodule (𝓞 E) (Fin n → E)), Module.Finite (𝓞 E) N → Submodule.span E (N : Set (Fin n → E)) = ⊤ → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ γ ∈ UPts hc.sig J (v.adicCompletion F), ((levelVL hc.sig J v N).map (MulAut.conj γ).toMonoidHom).relIndex (levelVL hc.sig J v N) = (levelVL hc.sig J v N).relIndex ((levelVL hc.sig J v N).map (MulAut.conj γ).toMonoidHom) := by
  intro F E _ _ _ _ _ _ hc n J hJ hd N hN hspan v γ hγ
  obtain ⟨δ, hδ, hσδ⟩ : ∃ δ : E, δ ≠ 0 ∧ hc.sig δ = -δ := by
    by_contra! h
    have hs : Function.Surjective (algebraMap F E) := fun a => (hc.fixed a).1 (by
      by_contra hne
      exact h (star a - a) (sub_ne_zero.2 hne) (by show star _ = _; simp))
    have := (LinearEquiv.ofBijective (Algebra.linearMap F E) ⟨(algebraMap F E).injective, hs⟩).finrank_eq
    rw [hc.deg2, Module.finrank_self] at this
    omega
  haveI : Submodule.IsLattice E N := ⟨Module.Finite.iff_fg.1 hN, hspan⟩
  obtain ⟨g, rfl⟩ := exists_toGL hc.sig J v hγ
  have h := relIndex_conj_comm (GlobalTheory.HeckeDual.modular_eq_one hc.sig J (fun x => star_star x) hδ hσδ
    ⟨fun i j => congrFun (congrFun hJ i) j, hd.ne_zero⟩ v) _ (GlobalTheory.AdelicU.isOpen_stabLoc hc.sig J N v)
    (GlobalTheory.AdelicU.isCompact_stabLoc hc.sig J N v) g
  have e : ((GlobalTheory.AdelicU.stabLoc hc.sig J N v).map (toGL hc.sig J v)).map
      (MulAut.conj (toGL hc.sig J v g)).toMonoidHom =
      ((GlobalTheory.AdelicU.stabLoc hc.sig J N v).map (MulAut.conj g).toMonoidHom).map (toGL hc.sig J v) := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext1 x
    simp
  rw [← map_stabLoc, e, Subgroup.relIndex_map_map_of_injective _ _ (toGL_injective _ _ _),
    Subgroup.relIndex_map_map_of_injective _ _ (toGL_injective _ _ _), h]
end GlobalTheory.StabConjIndex
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
section Record
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
variable {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
theorem relIndex_at_g {N : Submodule (𝓞 E) (Fin R.k → E)}
    (hN : HasFrames sp N) (i : Fin 2)
    (hp : (gp i).Prime) (v : HeightOneSpectrum (𝓞 F)) (hs : Nat.card (𝓞 F ⧸ v.asIdeal) = gp i)
    (hv : (gp i : 𝓞 F) ∈ v.asIdeal)
    (h : L.Uloc v ≤ levelVL sp.cm.sig sp.gram0 v N) :
    (((L.Uloc v).relIndex (levelVL sp.cm.sig sp.gram0 v N) : ℕ) : ℝ) =
      idxColLoc (gp i) R.k := by
  obtain ⟨b, hb, hbN⟩ := hN.2.2 v
  have hsw := L.splitG_sig i v hv
  have hint := GlobalTheory.mem_intV_iff_of_splitting _ _ sp.cm v (GlobalTheory.ringEquiv_adicCompletion_mem_integers_iff _ v) _ hsw
  have hlev := GlobalTheory.split_stabGL_iff_mem_range _ _ _ _ _ _ hsw hint _ _ b _ hb hbN
  have hfr := L.Uloc_g i v hv
  have hex := GlobalTheory.OverCompare.existsUnique_upts sp.cm.sig sp.gram0 sp.baseGram_isHermitian
    (GlobalTheory.OverCompare.gram_matrix_det_unit sp) _ _ hsw
  generalize bc (n := Fin R.k) ((RingHom.fst _ _).comp (L.splitG i v hv).toRingHom) = p at hlev hfr hex
  have hsur : ∀ y, ∃ g ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F), p g = y := fun y => by
    obtain ⟨g, hg, -⟩ := hex y
    exact ⟨g.1, g.2, hg⟩
  have hK : levelVL sp.cm.sig sp.gram0 v N =
      pull (UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) p (p b)
        (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).range := by
    ext g
    rw [mem_pull]
    exact and_congr_right fun hg => hlev g hg
  have hU : L.Uloc v = pull (UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) p
      (L.frG i v hv) (iwU F R.k v) := by
    ext g
    rw [mem_pull]
    exact ⟨fun hg => ⟨L.Uloc_le v hg, (hfr g (L.Uloc_le v hg)).1 hg⟩, fun hg => (hfr g hg.1).2 hg.2⟩
  obtain ⟨γ, hγ, eγ⟩ := hsur (L.frG i v hv * (p b)⁻¹)
  have hu := GlobalTheory.StabConjIndex.relIndex_conj_levelVL _ _ sp.cm _ _ sp.baseGram_isHermitian (GlobalTheory.OverCompare.gram_matrix_det_unit sp) N hN.1
    hN.2.1 v _ hγ
  have e : (levelVL sp.cm.sig sp.gram0 v N).map (MulAut.conj γ).toMonoidHom =
      pull (UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) p (L.frG i v hv)
        (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).range := by
    rw [hK, map_conj_pull _ _ _ hγ, eγ, inv_mul_cancel_right]
  rw [e] at hu
  rw [relIndex_eq_of_symm hu h (hU ▸ pull_mono _ _ _ (congPre_le _ _ _)), hU, relIndex_pull hsur, iwU,
    GlobalTheory.CongIndex.relIndex_congPre _ _ _ (FaithfulSMul.algebraMap_injective _ _)]
  exact GlobalTheory.UniIndexPrime.index_upperUni _ _ _ hp ((card_residue v).trans hs)
end Record
end GlobalTheory.LevelIndex
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
section Record
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
theorem relIndex_selfDual {N N' : Submodule (𝓞 E) (Fin R.k → E)}
    (hN : HasFrames sp N)
    (hN' : HasFrames sp N')
    (v : HeightOneSpectrum (𝓞 F))
    {U : Subgroup (GL (Fin R.k) (E ⊗[F] v.adicCompletion F))}
    (h : U ≤ levelVL sp.cm.sig sp.gram0 v N) (h' : U ≤ levelVL sp.cm.sig sp.gram0 v N') :
    U.relIndex (levelVL sp.cm.sig sp.gram0 v N) = U.relIndex (levelVL sp.cm.sig sp.gram0 v N') := by
  obtain ⟨b, hb, hbN⟩ := hN.2.2 v
  obtain ⟨b', hb', hbN'⟩ := hN'.2.2 v
  have hγ := mul_inv_mem_UJ hb hb'
  have e : (levelVL sp.cm.sig sp.gram0 v N).map (MulAut.conj (b' * b⁻¹)).toMonoidHom =
      levelVL sp.cm.sig sp.gram0 v N' := map_conj_level hγ fun x => by
    rw [hbN, hbN', Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left]
  have hu := GlobalTheory.StabConjIndex.relIndex_conj_levelVL _ _ sp.cm _ _ sp.baseGram_isHermitian (GlobalTheory.OverCompare.gram_matrix_det_unit sp) N hN.1
    hN.2.1 v _ hγ
  rw [e] at hu
  exact relIndex_eq_of_symm hu h h'
end Record
end GlobalTheory.LevelIndex
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
section Record
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
variable {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
theorem relIndex_level (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1) {f : ℕ}
    (hg : ∀ i, Nat.card {v : HeightOneSpectrum (𝓞 F) // (gp i : 𝓞 F) ∈ v.asIdeal} = f ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (gp i : 𝓞 F) ∈ v.asIdeal → Nat.card (𝓞 F ⧸ v.asIdeal) = gp i)
    (hT : Nat.card {v : HeightOneSpectrum (𝓞 F) // (A.T : 𝓞 F) ∈ v.asIdeal} = f ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (A.T : 𝓞 F) ∈ v.asIdeal → Nat.card (𝓞 F ⧸ v.asIdeal) = A.T)
    (hfr : ∀ N, IsSelfDualLat (sp.cm.sig : E →+* E) sp.gram0 N → HasFrames sp N)
    (H : HasOverLattice L) {N : Submodule (𝓞 E) (Fin R.k → E)}
    (hN₁ : IsSelfDualLat (sp.cm.sig : E →+* E) sp.gram0 N) (hUK : L.U ≤ levelAfL sp.cm.sig sp.gram0 N) :
    ((L.U.relIndex (levelAfL sp.cm.sig sp.gram0 N) : ℕ) : ℝ) =
      idxColLoc (gp 0) R.k ^ f * idxColLoc (gp 1) R.k ^ f * ((A.T : ℝ) ^ R.k - 1) ^ f := by
  classical
  obtain ⟨hTg, N₀, hN₀, hloc, hle₀, -⟩ := H
  have hN := hfr N hN₁
  have hN₀' := hfr N₀ ⟨hN₀.1, hN₀.2.1, hN₀.2.2.1⟩
  have hK := GlobalTheory.LatticeStabLocal.mem_levelAfL_iff _ _ sp.cm.sig _ sp.gram0 N hN.1
  have hle : ∀ v, L.Uloc v ≤ levelVL sp.cm.sig sp.gram0 v N := fun v x hx => by
    obtain ⟨g, hg, e, h1⟩ := exists_glue v x (L.Uloc_le v hx)
    have hgU : g ∈ L.U := (L.U_eq g).2 ⟨hg, fun w => by
      by_cases hw : w = v
      · subst hw; rwa [e]
      · rw [h1 w hw]; exact one_mem _⟩
    exact e ▸ ((hK g).1 (hUK hgU)).2 v
  have hT' := A.T_prime
  have hidx := GlobalTheory.relIndex_eq_prod_local _ _ _ (fun v => bc (n := Fin R.k) (prV (E := E) v)) _
    (levelAfL sp.cm.sig sp.gram0 N) L.U (fun v => levelVL sp.cm.sig sp.gram0 v N) L.Uloc
    (((finite_over (hp 0)).toFinset ∪ (finite_over (hp 1)).toFinset) ∪ (finite_over hT').toFinset)
    (fun v x hx => exists_glue v x hx.1) hK L.U_eq (fun v hv => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or] at hv
      have e : L.Uloc v = levelVL sp.cm.sig sp.gram0 v N₀ := by
        rw [L.Uloc_hyp v hv.1.1 hv.1.2 hv.2]
        exact congrArg (level _ _) (hN₀.2.2.2.2.2 v hv.2).symm
      rw [← Subgroup.relIndex_eq_one, relIndex_selfDual hN hN₀' v (hle v) (hle₀ v), e,
        Subgroup.relIndex_self])
  rw [hidx, Nat.cast_prod, Finset.prod_union, Finset.prod_union,
    prod_over (hp 0) (hg 0).1 _ _ fun v hv => relIndex_at_g L hN 0 (hp 0) v ((hg 0).2 v hv) hv (hle v),
    prod_over (hp 1) (hg 1).1 _ _ fun v hv => relIndex_at_g L hN 1 (hp 1) v ((hg 1).2 v hv) hv (hle v),
    prod_over hT' hT.1 _ ((A.T : ℝ) ^ R.k - 1) fun v hv => by
      obtain ⟨φ, hφ⟩ := hloc v hv
      rw [relIndex_selfDual hN hN₀' v (hle v) (hle₀ v)]
      exact local_level_relIndex_at_level_prime_selfDual L v (hT.2 v hv) hv hφ]
  · rw [Finset.disjoint_left]
    intro v h0 h1
    exact not_mem_both (hp 0) (hp 1) hne v (by simpa using h0) (by simpa using h1)
  · rw [Finset.disjoint_left]
    intro v h0 h1
    rcases Finset.mem_union.1 h0 with h | h
    · exact not_mem_both hT' (hp 0) (hTg 0) v (by simpa using h1) (by simpa using h)
    · exact not_mem_both hT' (hp 1) (hTg 1) v (by simpa using h1) (by simpa using h)
end Record
end GlobalTheory.LevelIndex
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
theorem indexKU_of_selfDualOverBase (H : SelfDualOverBase) : IndexKU := by
  intro D Lv u
  letI := D.host.cmStar
  intro hg hT N hN hUK
  exact relIndex_level (Lv u) D.host.g_prime D.host.g_ne hg hT
    (fun N hN => ⟨hN.1, hN.2.1, fun v => GlobalTheory.SelfDualFrame.exists_frame D N v hN⟩) (H D Lv u hT) hN hUK
end GlobalTheory.LevelIndex
end
end
section
namespace GlobalTheory.LevelIndex
theorem selfDualLatticeIndex_stabiliserLevelIndexFormula : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.StabiliserLevelIndexFormula :=
  GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.indexKU_iff.mp
    (GlobalTheory.LevelIndex.indexKU_of_selfDualOverBase
      (GlobalTheory.OverCompare.overLattice_iff_selfDualOverBase.mp GlobalTheory.OverLat.overLattice))
end GlobalTheory.LevelIndex
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.StabiliserLevelIndexFormula := by
  first | exact @GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | exact GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | (intros; apply GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula <;> assumption)
end
section
namespace GlobalTheory.ColClassNumber
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice
theorem classNumber_all (D : D7) (Lv : LevelData D) : ClassNumberFormula₂ D Lv :=
  classNumber_of_index GlobalTheory.T.selfDualLattice_over_columnBaseLattice GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula D Lv
end GlobalTheory.ColClassNumber
end
section
namespace GlobalTheory.ColClassNumber
open Formalism.MainNotions
theorem classNumber_closed (𝒞 : FamClass) :
    Closed 𝒞 fun Fm _ => ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.ClassNumberFormula₂ (Fm.D x i) (Fm.ex x hx i).lev :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
    fun Fm _ _ _ x hx i => classNumber_all (Fm.D x i) (Fm.ex x hx i).lev⟩⟩
end GlobalTheory.ColClassNumber
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.R0
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem.Top GlobalTheory.Fc
theorem solution (𝒜 : FamClass) : ClassCountBoundAllPoints 𝒜 := by
  exact GlobalTheory.ColClassNumber.classNumber_closed (W1 𝒜)
