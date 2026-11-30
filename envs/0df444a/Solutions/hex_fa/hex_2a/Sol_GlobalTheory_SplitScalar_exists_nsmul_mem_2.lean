-- Prove2me | solution 2 for GlobalTheory.SplitScalar.exists_nsmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T03:19:32.646654+00:00
-- url     : https://prove2.me/submissions/7e8a5760-02d6-4fda-9227-3caa868fbeb4

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open GlobalTheory.LatVac GlobalTheory.DualPairCheck
variable {D : D7}
theorem parts_inj_aux {F E A B : Type} [Field F] [AddCommGroup E] [Module F E] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (z : (A × B) ⊗[F] E)
    (h1 : TensorProduct.map (LinearMap.fst F A B) (LinearMap.id : E →ₗ[F] E) z = 0)
    (h2 : TensorProduct.map (LinearMap.snd F A B) (LinearMap.id : E →ₗ[F] E) z = 0) : z = 0 := by
  have key : ∀ w : (A × B) ⊗[F] E, TensorProduct.prodLeft F F A B E w =
      (TensorProduct.map (LinearMap.fst F A B) LinearMap.id w,
        TensorProduct.map (LinearMap.snd F A B) LinearMap.id w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul r e => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; rfl
  apply (TensorProduct.prodLeft F F A B E).injective
  rw [key, h1, h2, map_zero]; rfl

open Filter Topology
theorem vnat_aux (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    Valued.v ((p : v.adicCompletion K)) = v.valuation K ((p : 𝓞 K) : K) := by
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]; simp


theorem natCast_nhds_aux (K : Type) [Field K] [NumberField K] (W : Set (FiniteAdeleRing (𝓞 K) K))
    (hW : W ∈ 𝓝 0) : ∃ N : ℕ, 0 < N ∧ (N : FiniteAdeleRing (𝓞 K) K) ∈ W := by
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun _ => Valued.isOpen_valuationSubring _
  let f := RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite
  have e := RestrictedProduct.nhds_zero_eq_map_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (B := fun v => v.adicCompletionIntegers K) hopen
  have hW' : f ⁻¹' W ∈ 𝓝 (0 : Π v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) := by
    have : W ∈ 𝓝 (f 0) := hW
    rw [e] at this; exact this
  have hb : ∀ v : HeightOneSpectrum (𝓞 K), (𝓝 (0 : v.adicCompletionIntegers K)).HasBasis (fun _ => True)
      (fun γ : (MonoidWithZeroHom.ValueGroup₀ (MonoidWithZeroHom.ofClass (Valued.v (R := v.adicCompletion K))))ˣ =>
        Subtype.val ⁻¹' {x : v.adicCompletion K | Valued.v.restrict x < γ.1}) := by
    intro v
    have h := (Valued.hasBasis_nhds_zero (v.adicCompletion K) _).comap
      (Subtype.val : v.adicCompletionIntegers K → v.adicCompletion K)
    have e0 : 𝓝 (0 : v.adicCompletionIntegers K) =
        Filter.comap Subtype.val (𝓝 (0 : v.adicCompletion K)) := by
      rw [nhds_subtype_eq_comap]; rfl
    rw [e0]; exact h
  have hpi := Filter.hasBasis_pi hb
  rw [nhds_pi] at hW'
  obtain ⟨⟨I, γ⟩, ⟨hI, -⟩, hsub⟩ := hpi.mem_iff.1 hW'
  classical
  set a : ℕ := ∏ v ∈ hI.toFinset, Ideal.absNorm v.asIdeal with ha
  have hapos : 0 < a := by
    rw [ha]; apply Finset.prod_pos; intro v _
    exact Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hvle : ∀ v : HeightOneSpectrum (𝓞 K), ∀ p : ℕ, Valued.v ((p : v.adicCompletion K)) ≤ 1 := by
    intro v p; rw [vnat_aux]; exact v.valuation_le_one _
  have hvlt : ∀ v ∈ I, Valued.v ((a : v.adicCompletion K)) < 1 := by
    intro v hv
    rw [ha, Nat.cast_prod, map_prod, ← Finset.prod_erase_mul _ _ (hI.mem_toFinset.2 hv)]
    have h1 : Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion K) < 1 := by
      rw [vnat_aux, HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact_mod_cast Ideal.absNorm_mem v.asIdeal
    calc _ ≤ 1 * Valued.v ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion K) := by
          exact mul_le_mul_of_nonneg_right (Finset.prod_le_one' fun w _ => hvle v _) zero_le'
      _ < 1 := by rw [one_mul]; exact h1
  have hk : ∀ v ∈ I, ∃ k : ℕ, Valued.v ((a : v.adicCompletion K)) ^ k <
      Units.mk0 (MonoidWithZeroHom.ValueGroup₀.embedding (γ v).1)
        (by
          have := (γ v).ne_zero
          intro h; apply this
          exact MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm)) :=
    fun v hv => exists_pow_lt₀ (hvlt v hv) _
  choose! k hk using hk
  set K0 : ℕ := 1 + ∑ v ∈ hI.toFinset, k v with hK0
  refine ⟨a ^ K0, pow_pos hapos _, ?_⟩
  have hmem : (fun v : HeightOneSpectrum (𝓞 K) => ((a ^ K0 : ℕ) : v.adicCompletionIntegers K)) ∈ I.pi
      fun i => Subtype.val ⁻¹' {x : i.adicCompletion K | Valued.v.restrict x < (γ i).1} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hle : k v ≤ K0 := by
      rw [hK0]; have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (hI.mem_toFinset.2 hv); omega
    push_cast
    rw [map_pow]
    calc Valued.v ((a : v.adicCompletion K)) ^ K0 ≤ Valued.v ((a : v.adicCompletion K)) ^ k v :=
          pow_le_pow_right_of_le_one' (hvle v a) hle
      _ < _ := hk v hv
  exact hsub hmem
theorem solution {m n : ℕ} (U : AddSubgroup (Mx D m n)) (hU : IsOpen (U : Set (Mx D m n))) {y : Mx D m n}
    (hy : y.map (infPart D) = 0) : ∃ N : ℕ, 0 < N ∧ N • y ∈ U := by
  have hfin : ∀ z : AE D, infPart D z = 0 → (pairA D.host.F 0 1 : AF D.host.F) • z = z := by
    intro z hz
    have hi : infPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1)) = 0 := by
      show (fstA D.host.F (pairA D.host.F 0 1)) ⊗ₜ[D.host.F] (1 : D.host.E) = 0
      exact TensorProduct.zero_tmul _ _
    have hf : finPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1)) = 1 := rfl
    rw [Algebra.smul_def]
    exact sub_eq_zero.1 (parts_inj_aux (A := Ainf D.host.F) (B := Af D.host.F) _
      (show infPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1) * z - z) = 0 by
        rw [map_sub, map_mul, hi, hz, mul_zero, sub_self])
      (show finPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1) * z - z) = 0 by
        rw [map_sub, map_mul, hf, one_mul, sub_self]))
  have hy' : ∀ i j, infPart D (y i j) = 0 := fun i j => congrFun (congrFun hy i) j
  haveI : ContinuousSMul (AF D.host.F) (AE D) := ModuleTopology.continuousSMul _ _
  let g : Af D.host.F → Mx D m n := fun c => (pairA D.host.F 0 c) • y
  have hg : Continuous g := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hp : Continuous fun c : Af D.host.F => pairA D.host.F 0 c := by
      show Continuous fun c : Af D.host.F => ((0 : Ainf D.host.F), c)
      exact continuous_const.prodMk continuous_id
    exact hp.smul continuous_const
  have hU0 : g ⁻¹' (U : Set (Mx D m n)) ∈ 𝓝 (0 : Af D.host.F) := by
    apply IsOpen.mem_nhds (hU.preimage hg)
    show (pairA D.host.F 0 0) • y ∈ U
    rw [show pairA D.host.F 0 0 = 0 from rfl, zero_smul]; exact U.zero_mem
  obtain ⟨N, hN, hNm⟩ := natCast_nhds_aux D.host.F _ hU0
  refine ⟨N, hN, ?_⟩
  have hgN : g N = N • y := by
    ext i j
    show (pairA D.host.F 0 (N : Af D.host.F)) • y i j = N • y i j
    rw [show pairA D.host.F 0 (N : Af D.host.F) = N • pairA D.host.F 0 1 by
      show ((0 : Ainf D.host.F), (N : Af D.host.F)) = N • ((0 : Ainf D.host.F), (1 : Af D.host.F))
      rw [Prod.smul_mk, smul_zero, nsmul_one], smul_assoc, hfin _ (hy' i j)]
  rw [← hgN]; exact hNm

