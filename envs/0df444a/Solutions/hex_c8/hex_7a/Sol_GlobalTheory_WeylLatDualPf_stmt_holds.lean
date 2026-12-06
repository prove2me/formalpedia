-- Prove2me | solution 1 for GlobalTheory.WeylLatDualPf.stmt_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:40:03.853612+00:00
-- url     : https://prove2.me/submissions/266e0b23-e1c8-4891-8baa-d6a43e3c89fb

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_f7.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramInjectivity_InstFintypeColChoice
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_c4.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwInjective
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_79.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingDualWeylStatement
import Definitions.hex_29.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatricesStatement
import Definitions.hex_1b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeIntegralColumnMinorExpansionStatement
import Definitions.hex_c2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFockFunctionalOnNablaXProductsStatement
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_5a.hex_93.Thm_GlobalTheory_WeylLatDualPf_canExpand
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_WeylLatDualPf_colLen_le
import Theorems.hex_b7.hex_3e.Thm_GlobalTheory_WeylLatDualPf_deX_trunc
import Theorems.hex_3c.hex_6d.Thm_GlobalTheory_WeylLatDualPf_dualData
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_WeylLatDualPf_expand_prod
import Theorems.hex_0c.hex_ba.Thm_GlobalTheory_WeylLatDualPf_fockFunctional
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_WeylLatDualPf_fock_reproducing_formula
import Theorems.hex_bb.hex_1b.Thm_GlobalTheory_WeylLatDualPf_nablaX_eq_prod
import Theorems.hex_6e.hex_f7.Thm_GlobalTheory_WeylLatDualPf_nint
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_WeylLatDualPf_nprod
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_WeylLatDualPf_nsum
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_WeylLatDualPf_sum_prod_eq
import Theorems.hex_48.hex_62.Thm_GlobalTheory_WeylLatDualPf_weylExpand
import Theorems.hex_5d.hex_fc.Thm_PI_WwInjectiveWork_wwInjective_of
import Theorems.hex_e2.hex_cd.Thm_cauchy_binet_minors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
attribute [local instance 2000] RelEmbedding.instFintype
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualPf
theorem solution : WeylLatticeDuality.Stmt := by
  intro p _ Lt T _ _ e he N nu ν hν h0 φ
  classical
  have hY : ∀ s, (nu s).colLen 0 ≤ N := fun s => colLen_le (nu s) (h0 s)
  set E := Equiv.ofBijective e he with hE
  have hμ : ∀ s, (fun r : Fin N => (nu s).rowLen r) = ν (e s) := fun s => funext fun r => hν s r
  have hrep := fun s => fock_reproducing_formula N (nu s) (hY s)
  have hnab := nablaX_eq_prod p N nu hY
  constructor
  · intro hφ
    choose ι hιF b d B Cm hB hCm hd hdW using fun s => dualData N (nu s) (hY s) (hrep s)
    set β : (∀ s, ι s) → MvPolynomial (Lt × ℕ × Fin N) ℂ_[p] := fun i => ∏ s, rho p N s (b s (i s)) with hβdef
    have hβ : ∀ i, φ (β i) = ∑ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
        (∏ s, (Cm s (i s) (J s) : ℂ_[p])) * φ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) := by
      intro i
      simp only [hβdef]
      rw [expand_prod p N b _ Cm hCm i, map_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, hnab]
    have hnabβ : ∀ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
        φ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) =
          ∑ i : (∀ s, ι s), (∏ s, (B s (J s) (i s) : ℂ_[p])) * φ (β i) := by
      intro J
      rw [hnab, expand_prod p N _ b B hB J, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

    have hcan : ∀ y : T → Matrix (Fin N) (Fin N) ℂ_[p],
        φ (WeylLatticeDuality.DeX N nu fun s => WeylLatticeDuality.colsOf (y (e s))) =
          ∑ i : (∀ s, ι s), φ (β i) * ∏ s, eval (fun k : Fin N × Fin N => y (e s) k.1 k.2)
            (map (Int.castRingHom ℂ_[p]) (d s (i s))) := by
      intro y
      set ev : Lt → MvPolynomial (Fin N × Fin N) ℤ →+* ℂ_[p] := fun s =>
        (eval (fun k : Fin N × Fin N => y (e s) k.1 k.2)).comp (map (Int.castRingHom ℂ_[p])) with hev
      have hev' : ∀ s P, eval (fun k : Fin N × Fin N => y (e s) k.1 k.2) (map (Int.castRingHom ℂ_[p]) P) = ev s P :=
        fun s P => rfl
      simp only [hev']
      rw [canExpand p e N nu hY φ y]
      simp only [hev', hnabβ, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hds : ∀ s, ev s (d s (i s)) =
          ∑ j, (B s j (i s) : ℂ_[p]) * ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) j) := by
        intro s
        rw [← hd s (i s), map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
      simp only [hds]
      rw [← sum_prod_eq (fun s j => (B s j (i s) : ℂ_[p]) * ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) j)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    have hfun : (fun y : T → Matrix (Fin N) (Fin N) ℂ_[p] =>
        φ (WeylLatticeDuality.DeX N nu fun s => WeylLatticeDuality.colsOf (y (e s)))) =
        ∑ i : (∀ s, ι s), fun y : T → Matrix (Fin N) (Fin N) ℂ_[p] => φ (β i) * ∏ s,
          eval (fun k : Fin N × Fin N => y (e s) k.1 k.2) (map (Int.castRingHom ℂ_[p]) (d s (i s))) := by
      funext y
      rw [hcan, Finset.sum_apply]
    rw [hfun]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ?_
    have key : ∀ s' s, s' = s → d s' (i s') = d s (i s) := by rintro _ _ rfl; rfl
    refine ⟨φ (β i), fun τ => d (E.symm τ) (i (E.symm τ)), ?_, fun τ => ?_, ?_⟩
    · rw [hβ i]
      refine nsum _ _ fun J _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (nprod _ _ fun s _ => nint _) (norm_nonneg _) (hφ J)
    · have h1 := hdW (E.symm τ) (i (E.symm τ))
      rw [hμ, show e (E.symm τ) = τ from E.apply_symm_apply τ] at h1
      exact h1
    · funext y
      congr 1
      refine Fintype.prod_equiv E _ _ fun s => ?_
      show _ = (eval fun k : Fin N × Fin N => y (E s) k.1 k.2) ((map (Int.castRingHom ℂ_[p])) (d (E.symm (E s)) (i (E.symm (E s)))))
      rw [key _ s (E.symm_apply_apply s)]
      rfl

  · intro hF J
    have key : ∀ F ∈ WeylLatticeDuality.DelW p T N ν, ∃ ψ : Module.Dual ℂ_[p] (MvPolynomial (Lt × ℕ × Fin N) ℂ_[p]),
        (∀ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
          ‖ψ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J))‖ ≤ 1) ∧
        ∀ y : T → Matrix (Fin N) (Fin N) ℂ_[p],
          ψ (WeylLatticeDuality.DeX N nu fun s => WeylLatticeDuality.colsOf (y (e s))) = F y := by
      intro F hF
      induction hF using AddSubgroup.closure_induction with
      | mem F hF =>
        obtain ⟨r, f, hr, hf, rfl⟩ := hF
        have hg : ∀ s, f (e s) ∈ Formalism.GradedWeylDivisibility.weyl ℤ N N (le_refl N) (fun r : Fin N => (nu s).rowLen r) := fun s => by
          rw [hμ s]; exact hf (e s)
        choose z hz1 hz2 using fun s => weylExpand N (nu s) (hY s) (hrep s) (f (e s)) (hg s)
        obtain ⟨Ψ, hΨ⟩ := fockFunctional p N nu hY (fun s => f (e s))
        set N0 : Lt → ℚ := fun s => Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl N) (fun r : Fin N => (nu s).rowLen r))
          (Formalism.GradedWeylDivisibility.hw ℚ (le_refl N) (fun r : Fin N => (nu s).rowLen r)) with hN0
        have hN0ne : ∀ s, ((N0 s : ℚ) : ℂ_[p]) ≠ 0 := fun s => by
          have := ((Formalism.GradedWeylDivisibility.fockQPos _ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl N) (fun r : Fin N => (nu s).rowLen r))
            (Formalism.GradedWeylDivisibility.hw ℚ (le_refl N) (fun r : Fin N => (nu s).rowLen r))).2 (Formalism.GradedWeylDivisibility.hwNe ℚ N N le_rfl _)).ne'
          exact_mod_cast this
        have hP0 : (∏ s, ((N0 s : ℚ) : ℂ_[p])) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hN0ne s
        have hψJ : ∀ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
            Ψ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) =
              (∏ s, (z s (J s) : ℂ_[p])) * ∏ s, ((N0 s : ℚ) : ℂ_[p]) := by
          intro J
          rw [hΨ J, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [hz1 s (J s)]
          push_cast
          rfl
        refine ⟨(r * (∏ s, ((N0 s : ℚ) : ℂ_[p]))⁻¹) • Ψ, fun J => ?_, fun y => ?_⟩
        · rw [LinearMap.smul_apply, hψJ, smul_eq_mul]
          have : r * (∏ s, ((N0 s : ℚ) : ℂ_[p]))⁻¹ * ((∏ s, (z s (J s) : ℂ_[p])) * ∏ s, ((N0 s : ℚ) : ℂ_[p])) =
              r * ∏ s, (z s (J s) : ℂ_[p]) := by
            field_simp
          rw [this, norm_mul]
          exact mul_le_one₀ hr (norm_nonneg _) (nprod _ _ fun s _ => nint _)
        · set ev : Lt → MvPolynomial (Fin N × Fin N) ℤ →+* ℂ_[p] := fun s =>
            (eval (fun k : Fin N × Fin N => y (e s) k.1 k.2)).comp (map (Int.castRingHom ℂ_[p])) with hev
          have hev' : ∀ s P, eval (fun k : Fin N × Fin N => y (e s) k.1 k.2) (map (Int.castRingHom ℂ_[p]) P) = ev s P :=
            fun s P => rfl
          have hfs : ∀ s, ev s (f (e s)) = ∑ j, (z s j : ℂ_[p]) * ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) j) := by
            intro s
            conv_lhs => rw [← hz2 s]
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
          rw [LinearMap.smul_apply, canExpand p e N nu hY Ψ y, smul_eq_mul]
          simp only [hev', hψJ]
          have h1 : ∀ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
              r * (∏ s, ((N0 s : ℚ) : ℂ_[p]))⁻¹ * (((∏ s, (z s (J s) : ℂ_[p])) * (∏ s, ((N0 s : ℚ) : ℂ_[p]))) *
                ∏ s, ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) (J s))) =
              r * ∏ s, ((z s (J s) : ℂ_[p]) * ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) (J s))) := by
            intro J
            rw [Finset.prod_mul_distrib]
            field_simp
          rw [Finset.mul_sum, Finset.sum_congr rfl fun J _ => h1 J, ← Finset.mul_sum,
            sum_prod_eq (fun s j => (z s j : ℂ_[p]) * ev s (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) j)),
            Finset.prod_congr rfl fun s _ => (hfs s).symm]
          congr 1
          refine Fintype.prod_equiv E _ _ fun s => ?_
          show _ = (eval fun k : Fin N × Fin N => y (E s) k.1 k.2) ((map (Int.castRingHom ℂ_[p])) (f (E s)))
          rfl
      | zero => exact ⟨0, fun J => by simp, fun y => by simp⟩
      | add F G _ _ ihF ihG =>
        obtain ⟨ψ, h1, h2⟩ := ihF
        obtain ⟨ψ', h1', h2'⟩ := ihG
        exact ⟨ψ + ψ', fun J => by
          rw [LinearMap.add_apply]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 J) (h1' J)),
          fun y => by rw [LinearMap.add_apply, h2, h2', Pi.add_apply]⟩
      | neg F _ ihF =>
        obtain ⟨ψ, h1, h2⟩ := ihF
        exact ⟨-ψ, fun J => by rw [LinearMap.neg_apply, norm_neg]; exact h1 J,
          fun y => by rw [LinearMap.neg_apply, h2, Pi.neg_apply]⟩
    obtain ⟨ψ, hψ1, hψ2⟩ := key _ hF
    have hzero : ∀ y' : Lt → Fin N → ℕ → ℂ_[p], (φ - ψ) (PI.WwInjective.DeX N nu y') = 0 := by
      intro y'
      obtain ⟨y, hy⟩ := deX_trunc e he N nu hY y'
      change (φ - ψ) (WeylLatticeDuality.DeX N nu y') = 0
      rw [hy, LinearMap.sub_apply, hψ2 y, sub_eq_zero]
    have h3 := PI.WwInjectiveWork.wwInjective_of cauchy_binet_minors Lt p N nu (φ - ψ) hzero J
    rw [LinearMap.sub_apply, sub_eq_zero] at h3
    change ‖φ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J))‖ ≤ 1
    rw [show φ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) =
      ψ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) from h3]
    exact hψ1 J
