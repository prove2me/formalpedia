-- Prove2me | solution 1 for GlobalTheory.ConstTanExp.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:08:00.071865+00:00
-- url     : https://prove2.me/submissions/f19164f7-a0e1-4398-8366-2aaace48aba4

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToUnitCompLeft
import Definitions.hex_62.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentValueEqJetConstantExpansion
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_d9.hex_36.Thm_GlobalTheory_FormalValue_exists_cohCharts
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_FormalValue_map_secVal_eq
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan
open GlobalTheory GlobalTheory.ConstTanExp
namespace GlobalTheory.ConstTanExp
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : Out.DegData R I}
    {A : Out.PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : Out.UnifPre I D A G)
    {e j : ℕ} {σ : Out.H0 U.LG.L j} {f : ∀ α : D.toPre.X, D.toPre.SecB j α} (h : U.ExpandsAt e j σ f)
    {K : Type} (q : K ≃ D.toPre.X) : ∃ F : Finset K, ∀ (S : Type) [CommRing S] [IsLocalRing S] (J : Ideal S)
      [IsAdicComplete J S] (s : Sp S ⟶ Sp R) (g : Out.GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left),
      FormalValue.IsFormalPt U J g x → ∀ (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι), ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL →
      ⊤ ≤ FormalValue.basePt g ⁻¹ᵁ D.toPre.P.L.U jM → ∀ (ω τ φ p : S) (B : K → S), IsUnit ω → IsUnit τ →
      ω * τ = (FormalValue.tau U J x jL jM).val * φ →
      (∀ α jf jt, FormalValue.CohCharts g (q α) jM jf jt →
        ω ^ j * (FormalValue.famVal g (f (q α)) jf * FormalValue.coordVal g (q α) jt) = B α * φ ^ j) →
      FormalValue.secVal U σ x jL = p * τ ^ j → p - ∑ α ∈ F, B α ∈ J ^ (e + 1) := by
  obtain ⟨F, hF⟩ := FormalValue.map_secVal_eq U h
  refine ⟨F.map q.symm.toEmbedding, fun S _ _ J _ s g x hx jL jM hL hM ω τ φ p B hω hτ e₁ hB hp => ?_⟩
  haveI := isLocalRing_quotient_pow (ne_top_of_isHausdorff J) e
  choose jf jt hc using FormalValue.exists_cohCharts g jM hM
  have e₂ := Ideal.Quotient.eq.1 ((hF S J s g x hx _ (Ideal.Quotient.mk _) Ideal.mk_ker.ge).2
    ((F.map q.symm.toEmbedding).map q.toEmbedding) jL jM jf jt
    (fun α hα => Finset.mem_map.2 ⟨q.symm α, Finset.mem_map_of_mem _ hα, q.apply_symm_apply α⟩) hL hM
    (fun α _ => hc α))
  rw [Finset.sum_map, hp] at e₂
  have e₃ : ω ^ j * ∑ α ∈ F.map q.symm.toEmbedding, FormalValue.famVal g (f (q α)) (jf (q α)) *
      FormalValue.coordVal g (q α) (jt (q α)) = (∑ α ∈ F.map q.symm.toEmbedding, B α) * φ ^ j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => hB α _ _ (hc _)
  rw [← Ideal.unit_mul_mem_iff_mem _ ((hω.mul hτ).pow j)]
  have e₄ := Ideal.mul_mem_left _ (ω ^ j) e₂
  have e₅ : (ω * τ) ^ j = (FormalValue.tau U J x jL jM).val ^ j * φ ^ j := by rw [e₁, mul_pow]
  refine (congrArg (· ∈ J ^ (e + 1)) ?_).mp e₄
  rw [mul_sub, mul_sub, mul_left_comm (ω ^ j) (_ ^ j)]
  refine congrArg₂ (· - ·) (by ring) ((congrArg (_ * ·) e₃).trans ?_)
  rw [e₅]
  ring
end GlobalTheory.ConstTanExp
