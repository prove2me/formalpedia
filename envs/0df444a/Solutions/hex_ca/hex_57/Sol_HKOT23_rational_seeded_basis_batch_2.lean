-- Prove2me | solution 2 for HKOT23.rational_seeded_basis_batch
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:50:19.509976+00:00
-- url     : https://prove2.me/submissions/bcd96361-bfa0-485c-bd0c-ef3e5c31b374
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1d.hex_7a.Thm_HKOT23_FiniteSampler_rational_walk_design
import Theorems.hex_d4.hex_af.Thm_HKOT23_FiniteSampler_compile_coherent_basis_batch_pos
import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

set_option linter.all false
set_option maxHeartbeats 1500000

open Classical in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ (m : ℕ) (P : PureTomography b m),
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∃ hbatch : ℕ, m = 2^hbatch) ∧
        let d : ℕ := 2^b
        let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
        let r0 := Real.sqrt τ/2000
        let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
        let lam := (((1/(d:ℝ)^100)/2)*r0^(2*p))/
          (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
        ∃ (H : IncoherentPurity.Adaptive.HaarBasis d)
          (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
          (h : ℕ) (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
          (V : Qubits h → Matrix.unitaryGroup (Fin d) ℂ),
          IsProbabilityMeasure μ ∧ 0 < m ∧
          16*145920*(204*(d:ℝ))/r0^2 ≤ (m:ℝ) ∧
          (∀ s : ℕ, s ≤ 2*p →
            ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
          μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r) ∧
          (∀ u : EuclideanSpace ℂ (Qubits b),
            Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) ∧
            ∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
              Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) ∧
          ∃ (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
            (num : Qubits h₀ → Section5IntegerMatrix d),
            (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) ∧
            (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
            (∀ w, (num w).Bounded 5) ∧
            ∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
              ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
                (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by 
  classical
  obtain ⟨A,hA,k,hDesign⟩ := HKOT23.FiniteSampler.rational_walk_design
  obtain ⟨K,hK,hCompile⟩ := HKOT23.FiniteSampler.compile_coherent_basis_batch_pos
  let C := K*A^4
  have hApos : 0 < A := by linarith
  have hKpos : 0 < K := by linarith
  have hCA : A ≤ C := by
    have H : A ≤ A^4 := by
      calc
        A = A^1 := (pow_one A).symm
        _ ≤ A^4 := pow_le_pow_right₀ hA (by decide)
    exact H.trans (le_mul_of_one_le_left (by positivity) hK)
  refine ⟨C,by positivity,3*k,?_⟩
  intro b hb τ hτ hτ'
  obtain ⟨m,L,h₀,g,num,H,μ,V,hm,hmPow,hμ,hmPos,hSampling,hL,hAlphabet,hnum,hLocal,hMoment,
    hLaw,hWord⟩ := hDesign b hb τ hτ hτ'
  obtain ⟨P,seed,loc,hSel,hSeed,hBasis,hSelection,hLoc,hCirc⟩ := hCompile b m L h₀ hb g hLocal
  let B : ℝ := ((b:ℝ)+1)^k
  let ℓ := 1+Real.log (1/τ)
  have hB : 1 ≤ B := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hℓ : 1 ≤ ℓ := by
    have ht := Real.log_nonneg (show 1 ≤ 1/τ from (le_div_iff₀ hτ).mpr (by linarith))
    dsimp [ℓ]
    linarith
  have hPower : ((b:ℝ)+1)^(3*k) = B^3 := by
    rw [Nat.mul_comm,pow_mul]
  have hLB : (L:ℝ) ≤ A*B*ℓ := hL
  have hNB : (2:ℝ)^h₀ ≤ A*B := hAlphabet
  have hNpos : 1 ≤ (2:ℝ)^h₀ := one_le_pow₀ (by norm_num)
  have hLength : (L:ℝ) ≤ (L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ) := by
    have hn : (1:ℝ) ≤ (h₀:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) h₀]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hNpos).trans
      (le_mul_of_one_le_right (by positivity) hn)
  have hBits : (h₀+1:ℝ) ≤ (2:ℝ)^h₀ := by
    exact_mod_cast h₀.lt_two_pow_self.succ_le
  have hCombined : (L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ) ≤ A^3*B^3*ℓ := by
    calc
      _ ≤ (A*B*ℓ)*(A*B)*(A*B) :=
        mul_le_mul
          (mul_le_mul hLB hNB (by positivity) (by positivity))
          (hBits.trans hNB) (by positivity) (by positivity)
      _ = _ := by ring
  have hAB : A^3 ≤ C := by
    exact (pow_le_pow_right₀ hA (by decide : 3 ≤ 4)).trans (le_mul_of_one_le_left (by positivity) hK)
  have hKAB : K*A^3 ≤ C := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide)) hKpos.le
  have hGeneral : (L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ) ≤ C*B^3*ℓ :=
    hCombined.trans (by gcongr)
  have hCom : K*((L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ)) ≤ C*B^3*ℓ := by
    calc
      _ ≤ K*(A^3*B^3*ℓ) := mul_le_mul_of_nonneg_left hCombined hKpos.le
      _ = (K*A^3)*B^3*ℓ := by ring
      _ ≤ _ := by gcongr
  refine ⟨m,P,hSel,?_,?_,?_,?_,hmPow,?_⟩
  · have H : (m:ℝ) ≤ A*(2:ℝ)^b/τ := by exact_mod_cast hm
    exact H.trans (by gcongr)
  · rw [hSeed,Nat.cast_mul,Nat.cast_mul,hPower]
    have h0 : (h₀:ℝ) ≤ (2:ℝ)^h₀*(h₀+1:ℝ) := by
      have hh := le_mul_of_one_le_left (show 0 ≤ (h₀:ℝ)+1 by positivity) hNpos
      linarith
    have hLM : (L:ℝ)*h₀ ≤ A^3*B^3*ℓ := by
      calc
        _ ≤ (L:ℝ)*((2:ℝ)^h₀*(h₀+1:ℝ)) := by gcongr
        _ = _ := (mul_assoc ..).symm
        _ ≤ _ := hCombined
    have H : (m:ℝ) ≤ A*(2:ℝ)^b/τ := by exact_mod_cast hm
    calc
      _ = (m:ℝ)*((L:ℝ)*h₀) := by ring
      _ ≤ (A*(2:ℝ)^b/τ)*(A^3*B^3*ℓ) := by gcongr
      _ = A^4*(2:ℝ)^b/τ*B^3*ℓ := by ring
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (by positivity) hK
  · intro r j
    rw [hPower]
    exact (hBasis r j).trans (by
      calc
        _ ≤ K*((L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ)) := mul_le_mul_of_nonneg_left hLength hKpos.le
        _ ≤ _ := hCom)
  · rw [hPower]
    apply hSelection.trans
    calc
      _ = (m:ℝ)*(K*((L:ℝ)*(2:ℝ)^h₀*(h₀+1:ℝ))) := by ring
      _ ≤ (m:ℝ)*(C*B^3*ℓ) := mul_le_mul_of_nonneg_left hCom (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨H,μ,L*h₀,seed,V,hμ,hmPos,hSampling,hMoment,hLaw,?_,L,h₀,loc,num,?_,?_,hnum,?_⟩
  · intro u
    refine ⟨?_,?_⟩
    · let d := 2^b
      let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
      let U := Matrix.unitaryGroup (Fin d) ℂ
      let f (z : U × Fin d) (j : Fin d) : ℂ :=
        ∑ i, star (z.1.val i j) * (F u).ofLp i
      have meas (j : Fin d) : Measurable (fun z : U × Fin d => f z j) := by
        apply Finset.measurable_sum _ fun i _ => ?_
        have H : Continuous (fun x : U => x.val i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
        exact (((continuous_star.comp H).measurable).comp measurable_fst).mul measurable_const
      have H : Measurable (fun z : U × Fin d => ∑ j : Fin d, if j=z.2 then f z j else 0) := by
        apply Finset.measurable_sum _ fun j _ => ?_
        apply Measurable.ite _ (meas j) measurable_const
        have E : {z : U × Fin d | j = z.2} = Prod.snd ⁻¹' ({j} : Set (Fin d)) := by ext z; simp [eq_comm]
        rw [E]
        exact measurable_snd (measurableSet_singleton j)
      apply Measurable.ennreal_ofReal
      apply Complex.continuous_normSq.measurable.comp
      convert H using 1
      funext z
      simp only [singleBornWeight,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
        Fintype.sum_ite_eq']
      rfl
    · intro r j x
      let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
      have Hm : (V (seed r j)).val =
          Matrix.reindex (bitsEquivFin b) (bitsEquivFin b)
            (List.ofFn (fun t : Fin L => (g (r ∘ loc j t)).val)).reverse.prod := by
        simpa only [hLoc,Function.comp_def] using (hWord (seed r j)).1
      unfold singleBornWeight
      change Complex.normSq (((V (seed r j)).valᴴ *ᵥ (F u).ofLp) (bitsEquivFin b x)) =
        Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)
      rw [Hm,hCirc]
      apply congrArg Complex.normSq
      rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
      apply Fintype.sum_equiv (bitsEquivFin b).symm
      intro i
      simp [Matrix.conjTranspose_apply,Matrix.reindex_apply,Matrix.submatrix_apply,F]
  · rw [hPower]
    exact hLength.trans hGeneral
  · rw [hPower]
    have H : A*B ≤ C*B^3 := by
      have hBpow := pow_le_pow_right₀ hB (by decide : 1 ≤ 3)
      rw [pow_one] at hBpow
      exact mul_le_mul hCA hBpow (by positivity) (by positivity)
    exact hNB.trans H
  · intro r j
    simpa only [hLoc,Function.comp_def] using (hWord (seed r j)).2
