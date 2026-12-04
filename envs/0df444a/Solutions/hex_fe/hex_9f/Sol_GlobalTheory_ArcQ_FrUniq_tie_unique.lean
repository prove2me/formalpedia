-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrUniq.tie_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:53:58.801078+00:00
-- url     : https://prove2.me/submissions/c4d46680-cc08-4323-bd24-31489879c236

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Theorems.hex_6d.hex_15.Thm_GlobalTheory_ArcQ_FrUniq_rigIso_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrUniq
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B : Scheme.{0}} {t : SAB H B} {f : Sp V ⟶ B}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x))
namespace GlobalTheory.ArcQ.FrUniq
theorem _root_.solution (hG : Out.GlobalFnsSt) {s s' : LB.Sec (PPx x)} (h : Comparison₂ m1 m2 θ s) (h' : Comparison₂ m1 m2 θ s') :
    s = s' := by
  obtain ⟨w1, w2, σ, r1, r2, a, b⟩ := h
  obtain ⟨w1', w2', σ', r1', r2', a', b'⟩ := h'
  obtain rfl : w1 = w1' := rigIso_unique m1 hG m1 r1 r1'
  obtain rfl : w2 = w2' := rigIso_unique m2 hG m1 r2 r2'
  have hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) k, r z ∈ G.PP.L.U k →
      gs r z _ (σ.f k) = gs r z _ (σ'.f k) := fun Z r z k hk => by
    obtain ⟨j, hj⟩ := exists_chart t.PP.isLB (m2.φ (r z))
    exact (Units.mul_right_inj _).1 ((b Z r z j k hj hk).symm.trans (b' Z r z j k hj hk))
  obtain ⟨h, hφ, -, -, h0g⟩ := exists_inv m1
  have : ∀ i, s.f i = s'.f i := by
    intro (i : Fin 1 → Xo.univ.t.PP.L.ι)
    obtain ⟨j, rfl⟩ : ∃ j, i = fun _ => j := ⟨i 0, funext fun k => congrArg i (Subsingleton.elim k 0)⟩
    refine fn_ext fun y hy => ?_
    have mφ : m1.φ (h y) ∈ Xo.univ.t.PP.L.U j :=
      (congrArg (fun q => q y ∈ Xo.univ.t.PP.L.U j) hφ).mpr (Set.mem_iInter.1 hy 0)
    obtain ⟨k, hk⟩ := exists_chart G.PP.isLB (h y)
    have e := (a _ h y j k mφ hk).trans ((congrArg _ (hσ _ h y k hk)).trans (a' _ h y j k mφ hk).symm)
    rwa [h0g] at e
  cases s
  cases s'
  congr 1
  exact funext this
end GlobalTheory.ArcQ.FrUniq
