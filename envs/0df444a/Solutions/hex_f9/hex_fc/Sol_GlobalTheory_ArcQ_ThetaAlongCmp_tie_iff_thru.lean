-- Prove2me | solution 1 for GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_thru
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:25.550645+00:00
-- url     : https://prove2.me/submissions/5852f3f5-1ff2-4050-90cd-69126ef57a75

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
import Theorems.hex_da.hex_69.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_rigIso_unique
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_Reg_LiftUnique_cube_rig_comp
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)
namespace GlobalTheory.ArcQ.ThetaAlongCmp
theorem _root_.solution (hG : Out.GlobalFnsSt) (hx : x = u ≫ p) (hu : u ≫ q = f ≫ χ) (e₁ : m1.φ = m.φ ≫ n0.φ)
    (e₂ : m.φ ≫ n1.φ = m2.φ ≫ n2.φ)
    {w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)} {w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ)}
    {w₂ : LB.Iso t.PP.L (T.PP.L.pull n2.φ)} (r₀ : RigIso n0 w₀) (r₁ : RigIso n1 w₁) (r₂ : RigIso n2 w₂)
    (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x)) : Comparison₂ m1 m2 θ s ↔ Thru m1 m2 n0 n1 n2 m w₀ w₁ w₂ θ s := by
  obtain ⟨wm, rm⟩ := exists_rigIso m
  obtain ⟨W2, R2⟩ := exists_rigIso m2
  obtain ⟨W1, R1, T1⟩ := cube_rig_comp n0.cm m.cm m1.cm e₁ (by rw [m1.base, m.base, n0.base, hx]) _ _ _ w₀ wm r₀ rm
  obtain ⟨N, eN, WN, RN, TN⟩ := exists_comp_rig n1 m _ rfl r₁ rm
  obtain ⟨WN', RN', TN'⟩ := cube_rig_comp n2.cm m2.cm N.cm (eN.trans e₂)
    (by rw [N.base, m2.base, n2.base, hu]) _ _ _ w₂ W2 r₂ R2
  obtain rfl : WN = WN' := rigIso_unique N hG m1 RN RN'
  have sq : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) (j : T.PP.L.ι) (k : t.PP.L.ι) (k₁ : t₁.PP.L.ι)
      (i : G.PP.L.ι), n1.φ (m.φ (r z)) ∈ T.PP.L.U j → m2.φ (r z) ∈ t.PP.L.U k → m.φ (r z) ∈ t₁.PP.L.U k₁ →
      r z ∈ G.PP.L.U i → (gw w₁ (r ≫ m.φ) z j k₁).val * (gw wm r z k₁ i).val =
        (gw w₂ (r ≫ m2.φ) z j k).val * (gw W2 r z k i).val := fun Z r z j k k₁ i hj hk hk₁ hi => by
    rw [← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val ((TN Z r z j k₁ i hj hk₁ hi).symm.trans
      (TN' Z r z j k i ((congrArg (fun g => g (r z) ∈ T.PP.L.U j) eN).mpr hj) hk hi))
  constructor
  · rintro ⟨W1', W2', σ, R1', R2', a, b⟩ Z r z j k k₁ j₀ hj hk hk₁ hj₀
    obtain rfl : W1 = W1' := rigIso_unique m1 hG m1 R1 R1'
    obtain rfl : W2 = W2' := rigIso_unique m2 hG m1 R2 R2'
    obtain ⟨i, hi⟩ := exists_chart G.PP.isLB (r z)
    rw [a Z r z j₀ i hj₀ hi, b Z r z k i hk hi, T1 Z r z j₀ k₁ i hj₀ hk₁ hi, Units.val_mul]
    linear_combination (gw w₀ (r ≫ m.φ) z j₀ k₁).val * gs r z _ (σ.f i) * sq Z r z j k k₁ i hj hk hk₁ hi
  · intro h
    obtain ⟨σ, hσ⟩ := sec_pull_down ((isGen_iff W2).1 R2.1) t.PP.isLB G.PP.isLB θ
    refine ⟨W1, W2, σ, R1, R2, fun Z r z j₀ i hj₀ hi => ?_, hσ⟩
    obtain ⟨j, hj⟩ := exists_chart T.PP.isLB (n1.φ (m.φ (r z)))
    obtain ⟨k, hk⟩ := exists_chart t.PP.isLB (m2.φ (r z))
    obtain ⟨k₁, hk₁⟩ := exists_chart t₁.PP.isLB (m.φ (r z))
    have e := h Z r z j k k₁ j₀ hj hk hk₁ hj₀
    rw [hσ Z r z k i hk hi] at e
    refine (Units.mul_right_inj (gw w₁ (r ≫ m.φ) z j k₁)).1 (e.trans ?_)
    rw [T1 Z r z j₀ k₁ i hj₀ hk₁ hi, Units.val_mul]
    linear_combination -(gw w₀ (r ≫ m.φ) z j₀ k₁).val * gs r z _ (σ.f i) * sq Z r z j k k₁ i hj hk hk₁ hi
end GlobalTheory.ArcQ.ThetaAlongCmp
