-- Prove2me | solution 1 for GlobalTheory.SpecLevel.level_on_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:54.245152+00:00
-- url     : https://prove2.me/submissions/610de833-3c3e-4185-9310-a7b0ed21df0e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LePreimageOfUnit
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibresStatement
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Definitions.hex_46.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfRationalPoints
import Theorems.hex_7a.hex_eb.Thm_GlobalTheory_SpecLevel_fib_fst
import Theorems.hex_de.hex_61.Thm_GlobalTheory_SpecLevel_sec_eq_zero
import Theorems.hex_e7.hex_19.Thm_GlobalTheory_SpecLevel_pow_mem_Theta
import Theorems.hex_a9.hex_a1.Thm_GlobalTheory_SpecLevel_map_nsmul_eq_pow
import Theorems.hex_25.hex_d1.Thm_GlobalTheory_SpecLevel_left_toUnit_comp
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_SpecLevel_exists_germ_shift
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_AnArc_exists_Sum_ne_zero
import Theorems.hex_86.hex_97.Thm_GlobalTheory_AnArc_exists_isConvLine
import Theorems.hex_34.hex_0e.Thm_GlobalTheory_AnArc_summable_term
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_FibreFrame_exists_chart
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_FibreFrame_fib_fst
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_HolHom_le_preimage_iff
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_LevelUnique_torsion_eq_of_same_ratios
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_14.hex_f5.Thm_GlobalTheory_SpecGroup_ev_base
import Theorems.hex_c8.hex_fa.Thm_GlobalTheory_SpecGroup_le_preimage_of_unit
import Theorems.hex_f2.hex_66.Thm_GlobalTheory_SpecGroup_left_mul_of_comp
import Theorems.hex_81.hex_9b.Thm_GlobalTheory_SpecGroup_pi_add
import Theorems.hex_dc.hex_c3.Thm_GlobalTheory_SpecGroup_pi_frm
import Theorems.hex_e7.hex_c2.Thm_GlobalTheory_SpecGroup_val_base
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_24.hex_9e.Thm_GlobalTheory_T_thetaSections_extend_germRings_and_span_fibres
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecLevel
namespace GlobalTheory.SpecLevel
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp B) (o : Obj D l bb s) (A : AnArc (𝓞 E)) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A o.t y) (Γ : Germs) (Ψ : SpecPts Φ Γ), AnFin A → Φ.Rational → ∀ (k : ℕ) [NeZero k], ∃ T' ≥ Ψ.T, ∀ w : ℂ, T' < w.im → Function.Surjective (Ψ.pi w) → (∀ la, Ψ.pi w (A.Pw w la) = 1) → ∀ (ξ : 𝟙_ (Over S) ⟶ o.t.G) (la : A.La), ξ ^ k = 1 → Φ.LevelPt k (toUnit _ ≫ ξ) la → toUnit _ ≫ ξ = Ψ.pi w ((k : ℂ)⁻¹ • A.Pw w la) := by
  intro hL hL2 E _ _ _ H _ D l B _ bb S _ s o A y Φ Γ Ψ hA hR k _
  obtain ⟨T₁, hT₁, hsec⟩ := GlobalTheory.T.thetaSections_extend_germRings_and_span_fibres hL hL2 E H D l B bb S s o A y Φ Γ Ψ hA hR k
  obtain ⟨T₂, hsh⟩ := exists_germ_shift A Γ k
  obtain ⟨T₃, hT₃⟩ := A.exists_isConvLine
  refine ⟨max T₁ (max T₂ T₃), hT₁.trans (le_max_left _ _), fun w hw' surj per ξ la hξ hlev => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ : T₁ < w.im ∧ T₂ < w.im ∧ T₃ < w.im := by simpa using hw'
  have hw : Ψ.T < w.im := lt_of_le_of_lt hT₁ h₁
  obtain ⟨σt, hσt, σ₀, hσ₀, hval, hspan⟩ := hsec w hw h₁
  have hk : k ≠ 0 := NeZero.ne k
  obtain ⟨θ, hθ, hθ0⟩ := hA.2
  have hθk : θ ^ k ∈ A.Theta k 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact pow_mem_Theta A hθ n
  have hθk0 : θ ^ k ≠ 0 := fun e => hθ0 (funext fun z => pow_eq_zero_iff hk |>.1 (congrFun e z))
  have hv : ∀ α, ∀ th ∈ A.Theta k α, ∀ v j, ⊤ ≤ (Ψ.pi w v).left ⁻¹ᵁ o.t.PP.L.U j →
      ArcPts.sval (σ₀ α th) (fib (Ψ.pi w v)) j = A.Sum k α th w v * Ψ.fr w j v ^ k := fun α th hth v j hj =>
    hval α th hth v j (by rw [fib_fst]; exact hj)
  refine LevelUnique.torsion_eq_of_same_ratios hL hL2 E H D l B bb S s o ℂ (Ψ.yw w) A.V (Ψ.pi w) k _ _
    (fun _ => True) (σ₀ 0 (θ ^ k)) (Nat.one_le_iff_ne_zero.2 hk) ?_ ?_ (fun m _ u hu => ?_) ?_
    (fun _ _ _ _ => trivial) fun v _ t₁ t₂ j j' hj hj' => ?_
  · rw [← MonObj.comp_pow, hξ, MonObj.comp_one]
  · rw [← map_nsmul_eq_pow _ (SpecGroup.pi_add Ψ hw), ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul, per]
  · refine sec_eq_zero (objPolAV o) (Ψ.yw w) m u fun x j hj => ?_
    obtain ⟨v, rfl⟩ := surj x
    exact hu v j hj
  · obtain ⟨v, hv0⟩ := A.exists_Sum_ne_zero hk 0 hθk0 fun z => AnArc.summable_term hT₃ hk hθk h₃ (0, z)
    obtain ⟨j, hj⟩ := exists_chart o.t.PP.isLB ((Ψ.pi w v).left (default : PrimeSpectrum ℂ))
    have hj' := (HolHom.le_preimage_iff (Ψ.pi w v).left _).2 hj
    refine ⟨fun _ => j, fun e => ?_⟩
    have h0 : ArcPts.sval (σ₀ 0 (θ ^ k)) (fib (Ψ.pi w v)) j = 0 := by
      rw [ArcPts.sval, e]
      refine Points.valR_zero _ _ fun p hp => Set.mem_iInter.2 fun _ => ?_
      have := hj' hp
      rw [← fib_fst] at this
      exact this
    rw [hv 0 _ hθk v j hj'] at h0
    exact mul_ne_zero hv0 (pow_ne_zero _ ((SpecGroup.pi_frm Ψ hw v).1 j hj').ne_zero) h0
  · have e₀ : (Ψ.pi w v * (toUnit _ ≫ ξ)).left =
        spMap (Γ.ev w).toRingHom ≫ (Ψ.xt w hw v * (toUnit _ ≫ ξ)).left :=
      SpecGroup.left_mul_of_comp (T' := Over.mk (Ψ.yw w)) _ (SpecGroup.ev_base Ψ hw) (Ψ.pi_eq w hw v)
        (left_toUnit_comp ξ _ (SpecGroup.ev_base Ψ hw))
    have e₁ : (Φ.x v * (toUnit _ ≫ ξ)).left =
        spMap (Γ.R w).val.toRingHom ≫ (Ψ.xt w hw v * (toUnit _ ≫ ξ)).left :=
      SpecGroup.left_mul_of_comp (T' := Over.mk y) _ (SpecGroup.val_base Ψ hw) (Ψ.xt_gen w hw v).symm
        (left_toUnit_comp ξ _ (SpecGroup.val_base Ψ hw))
    have ht : ⊤ ≤ (Ψ.xt w hw v * (toUnit _ ≫ ξ)).left ⁻¹ᵁ o.t.PP.L.U j :=
      SpecGroup.le_preimage_of_unit (Γ.ev w).toRingHom (Γ.unit w) _ _ (e₀ ▸ hj)
    have hg : ⊤ ≤ (Φ.x v * (toUnit _ ≫ ξ)).left ⁻¹ᵁ o.t.PP.L.U j := by
      rw [e₁]
      exact fun p _ => ht (x := spMap (Γ.R w).val.toRingHom p) trivial
    have key : ∀ α α', ∀ th ∈ A.Theta k α, ∀ th' ∈ A.Theta k α',
        ArcPts.sval (σ₀ α th) (fib (Ψ.pi w v * (toUnit _ ≫ ξ))) j * A.Sum k α' th' w (v + (k : ℂ)⁻¹ • A.Pw w la) =
        ArcPts.sval (σ₀ α' th') (fib (Ψ.pi w v * (toUnit _ ≫ ξ))) j * A.Sum k α th w (v + (k : ℂ)⁻¹ • A.Pw w la) := by
      intro α α' th hth th' hth'
      obtain ⟨F, hF, hFe⟩ := hsh w h₂ la hlev.dvd α th hth v
      obtain ⟨F', hF', hFe'⟩ := hsh w h₂ la hlev.dvd α' th' hth' v
      have h := hlev.2.2 α α' th hth th' hth' v F F' j hF hF' hg
      rw [← hσt α th hth _ _ j e₁.symm ht, ← hσt α' th' hth' _ _ j e₁.symm ht, ← MulMemClass.coe_mul,
        ← MulMemClass.coe_mul, Subtype.val_inj] at h
      rw [hσ₀ α th _ _ j e₀ hj, hσ₀ α' th' _ _ j e₀ hj, ← hFe, ← hFe', ← map_mul, ← map_mul, h]
    obtain ⟨n₁, r₁, α₁, θ₁, m₁, s₁⟩ := hspan t₁
    obtain ⟨n₂, r₂, α₂, θ₂, m₂, s₂⟩ := hspan t₂
    rw [← SpecGroup.pi_add Ψ hw] at hj' ⊢
    rw [s₁ _ j hj, s₂ _ j hj, s₁ _ j' hj', s₂ _ j' hj', Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hv _ _ (m₁ b) _ j' hj', hv _ _ (m₂ a) _ j' hj']
    linear_combination (r₁ b * r₂ a * Ψ.fr w j' (v + (k : ℂ)⁻¹ • A.Pw w la) ^ k) * key _ _ _ (m₁ b) _ (m₂ a)
end GlobalTheory.SpecLevel
