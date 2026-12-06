-- Prove2me | solution 1 for GlobalTheory.StdCover.exists_value
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:46:44.400247+00:00
-- url     : https://prove2.me/submissions/3902ec8e-0f78-47db-bd88-6360a8df84c6

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Theorems.hex_3a.hex_5f.Thm_GlobalTheory_AlphaForm_totalDegree_harm
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_PlaceInt_hv_linear
import Theorems.hex_bc.hex_d9.Thm_GlobalTheory_PlaceInt_hv_pulls
import Theorems.hex_29.hex_e6.Thm_GlobalTheory_StdCover_exists_column
import Theorems.hex_97.hex_2d.Thm_GlobalTheory_StdCover_hv_push
import Theorems.hex_d4.hex_e5.Thm_GlobalTheory_StdCover_natCast_mul_bar
import Theorems.hex_34.hex_a3.Thm_GlobalTheory_StdCover_nrm_natCast
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_map_mem_HHa
import Theorems.hex_dd.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_refl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}
theorem solution [StarRing (𝓞 E)] {nab : NabV Xo c} {n : ℕ} {d : DeltaDat Xo c n} (hd : d.IsLev)
    (hn : IsNab Xo c nab) (hn₂ : IsNab d.Xo₂ d.c₂ d.nab₂) {m N : ℕ} {a : (E →+* ℂ) × ℕ → ℕ} {x q : Fin m → Dw.La}
    {P : MvPolynomial (LtN Dw m) c.F} (hN : Odd N) (hMN : l.M ∣ N) (hP : P ∈ harmA c a m)
    (hq : ∀ b, q b ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) ∧
      q b - (d.pd : 𝓞 E) • x b ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La))
    {k : Type} [Field k] [Algebra c.F k] [Algebra d.c₂.F k]
    (hk : ∀ t : c.F, algebraMap d.c₂.F k (d.eF t) = algebraMap c.F k t) {y : FrPt Xo c k} {y₂ : FrPt d.Xo₂ d.c₂ k}
    (hy : FrOver d y₂ y) {t : Fin m → (ptO d.Xo₂ y₂.x ⟶ d.Xo₂.univ.t.G)}
    (ht : ∀ b, t b ^ N = levPt d.Xo₂ y₂.x (q b) ∧ ∃ j : ℕ, KilledBy d.Xo₂ (d.l₂.Mb ^ j) (t b)) :
    ∃ v, ThValAt Xo c nab y x P v ∧ ∀ (z : Fin m → (ptO d.Xo₂ y₂.x ⟶ d.Xo₂.univ.t.G))
      (F : Fin m → LB.Sec (LPow d.Xo₂.univ.t.G d.Xo₂.univ.t.PP.L ((N : ℤ) ^ 2) (ptO d.Xo₂ y₂.x))),
      (∀ b, z b ^ N = 1) → (∀ b, IsUUOver d.Xo₂.univ.t.G d.Xo₂.univ.t.PP N y₂.s (z b) (t b) (F b)) →
      ∑ e ∈ (MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).support,
        algebraMap d.c₂.F k ((MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).coeff e) *
          ∏ b, d.nab₂ y₂ ((N : ℤ) ^ 2) (F b) (colOf e b) =
        (N : k) ^ (MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).totalDegree * v := by
  obtain ⟨κ, rfl⟩ := hMN
  obtain ⟨h0, hu, w, p, hw, p₂, p₁, hs⟩ := (FrameLift.frOver_iff d _ _).1 hy
  choose j hj using fun b => (ht b).2
  choose G G₂ hG hR hpl using fun b => exists_column d hd h0 hw p₂ p₁ hs (hq b).1 (hq b).2 hN (ht b).1 (hj b)
  refine ⟨thExpr Xo c nab y P G, ⟨k, inferInstance, inferInstance, AlgHom.id _ _, y, G,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id, PullbackSections.frMap_refl y, hG, rfl⟩, fun z F hz hF => ?_⟩
  have hs' : Function.Surjective (d.eF : c.F →+* d.c₂.F) := fun y => ⟨d.eF.symm y, d.eF.apply_symm_apply y⟩
  have hk' : ∀ t : c.F, algebraMap d.c₂.F k ((d.eF : c.F →+* d.c₂.F) t) = algebraMap c.F k t := hk
  generalize (d.eF : c.F →+* d.c₂.F) = f at hs' hk' ⊢
  have hP₂ : MvPolynomial.map f P ∈ HH d.c₂ a m := GlobalTheory.map_mem_HHa Dw.mult m f hs' _ _ _ P hP.1
  have lin := (hv_linear E H Dw d.l₂ d.Xo₂ d.c₂ hn.1 d.nab₂ hn₂ k y₂ m (MvPolynomial.map f P)).2.2
  have e₁ := hv_push hn hn₂ d.m h0 p₁ p₂ hw.1 hw.2 hu f hk' hP.1 (l.M ^ 2) _ (Nat.cast_pow l.M 2).symm G G₂ hR
  have e₂ := hv_pulls E H Dw d.l₂ d.Xo₂ d.c₂ hn.1 d.nab₂ hn₂ k y₂ (κ : 𝓞 E) (κ ^ 2) (l.M ^ 2) ((l.M * κ) ^ 2)
    (natCast_mul_bar H κ) (mul_pow _ _ _) m _ _ (fun b => hpl b (z b) (F b) (hz b) (hF b)) a _ hP₂
  rw [lin, e₂, ← lin, ← e₁, thExpr]
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdeg : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P f.injective]
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap c.F k).injective
  have hM : (l.M : k) ≠ 0 := Nat.cast_ne_zero.2 l.odd.pos.ne'
  rw [nrm_natCast, ← AlphaForm.totalDegree_harm c hP hP0, hdeg]
  simp only [map_inv₀, map_pow, map_natCast, Nat.cast_mul, mul_pow]
  field_simp
