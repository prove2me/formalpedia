-- Prove2me | solution 1 for GlobalTheory.ThetaLower.value_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:47.273762+00:00
-- url     : https://prove2.me/submissions/94608fc5-2215-4ae1-81d3-f67c78626b62

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupGenTies
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GCauchyHolds
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFn
import Definitions.hex_3c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleValuePeriods
import Definitions.hex_a2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivLevelSqEqAlpha
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HmEqDiagonal
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Definitions.hex_f5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTorusAtOfIsTorusOf
import Definitions.hex_ea.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivProdFockEqTranslate
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsPiActLOfIsTorusOf
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRepsLevelTranslates
import Definitions.hex_a3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DatumNsmulEqZero
import Definitions.hex_75.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DeterminantBlockProductRenameTorusPolynomial
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Theorems.hex_84.hex_92.Thm_GlobalTheory_AlphaChain_polyDeriv_levelSq_eq_alpha
import Theorems.hex_71.hex_4e.Thm_GlobalTheory_AnVal_polyDeriv_prod_fock_eq_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaLower
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Classical
theorem solution {H : Host E} {Dw : Datum H} (T : I2.PT E) {g n : ℕ} (e : Fin g ≃ Lt1 Dw)
    (ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T.dim) (Hm : Matrix (Fin g) (Fin g) ℂ) (θ : (Fin g → ℂ) → ℂ)
    (hH : ∀ z w, I2.Hf (ψ z) (ψ w) = hermForm Hm z w) (hθ : Differentiable ℂ θ)
    (rl : (E →+* ℂ) → (E →+* ℂ)) (hd : ∀ τ, Dw.mult τ ≤ T.dim (rl τ)) (t : ℂ)
    (hrow : ∀ j, ∃ h : ((e j).2 : ℕ) < T.dim (rl (e j).1), ψ (Pi.single j 1) =
      t • EuclideanSpace.single (⟨rl (e j).1, ⟨(e j).2, h⟩⟩ : I2.Idx T.dim) (1 : ℂ))
    (α : 𝓞 E) (M : ℕ) (hα : α * H.bar α = (M : 𝓞 E)) (Q : MvPolynomial (LtN Dw n) ℂ) (κ : ℂ)
    (hκ : ∀ m ∈ Q.support, (m.prod fun ℓ k => rl ℓ.1 ((H.bar α : 𝓞 E) : E) ^ k) = κ)
    (a : Fin n → Fin g → ℂ) :
    I2.polyDeriv Q (letDir e) (fun z => ∏ b, fock Hm ((M : ℤ) ^ 2) (a b) (fun w => θ ((M : ℂ) • w)) (z b)) 0 =
      κ * I2.polyDeriv Q (fun ℓ => t • I2.dir ((ℓ.2.2, ⟨rl ℓ.1, Fin.castLE (hd ℓ.1) ℓ.2.1⟩) : I2.Letter n T.dim))
        (T.U M (fun b => I2.act (H.bar α) (-ψ (a b))) (I2.s0 T (vspActL α) fun v => θ (ψ.symm (v 0)))) 0 := by
  have hdir : (fun (ℓ : LtN Dw n) b => ψ (letDir e ℓ b)) = fun ℓ => t •
      I2.dir ((ℓ.2.2, ⟨rl ℓ.1, Fin.castLE (hd ℓ.1) ℓ.2.1⟩) : I2.Letter n T.dim) := by
    have h1 : ∀ y : Lt1 Dw, ψ (Pi.single (e.symm y) 1) = t •
        EuclideanSpace.single (⟨rl y.1, Fin.castLE (hd y.1) y.2⟩ : I2.Idx T.dim) (1 : ℂ) := by
      intro y
      obtain ⟨j, rfl⟩ := e.surjective y
      obtain ⟨h, hh⟩ := hrow j
      rw [e.symm_apply_apply]
      exact hh
    funext ℓ b
    by_cases hb : b = ℓ.2.2
    · subst hb
      simp only [letDir, I2.dir, Pi.smul_apply, Pi.single_eq_same]
      exact h1 ⟨ℓ.1, ℓ.2.1⟩
    · simp [letDir, I2.dir, hb]
  have hs : Differentiable ℂ fun v : Fin 1 → I2.Vsp T.dim => θ (ψ.symm (v 0)) :=
    hθ.comp ((LinearMap.toContinuousLinearMap ψ.symm.toLinearMap).differentiable.comp (differentiable_apply 0))
  rw [polyDeriv_prod_fock_eq_translate E T g ψ Hm θ hH hθ, hdir]
  refine GlobalTheory.AlphaChain.polyDeriv_levelSq_eq_alpha E T α (H.bar α) M n (H.bar_eq α) hα _ hs _ _ _ _
      (fun ℓ => rl ℓ.1 ((H.bar α : 𝓞 E) : E)) κ ?_ hκ
  intro ℓ b
  ext i
  by_cases hb : b = ℓ.2.2
  · subst hb
    by_cases hi : i = ⟨rl ℓ.1, Fin.castLE (hd ℓ.1) ℓ.2.1⟩
    · subst hi
      simp [I2.act, I2.dir]
    · simp [I2.act, I2.dir, hi]
  · simp [I2.act, I2.dir, hb]
