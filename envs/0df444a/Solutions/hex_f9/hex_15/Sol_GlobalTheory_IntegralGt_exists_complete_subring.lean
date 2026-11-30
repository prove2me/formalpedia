-- Prove2me | solution 1 for GlobalTheory.IntegralGt.exists_complete_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:44.285122+00:00
-- url     : https://prove2.me/submissions/d7e937eb-4488-41fa-a032-f8d2c2767acc

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f9.hex_1a.Thm_GlobalTheory_ZH_isIntegral_padicIntToOO
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.IntegralGt
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.IntegralGt
theorem _root_.solution [IsAdicComplete (maximalIdeal V) V] [CharZero V] (j : V →+* OO p)
    (hj : Function.Injective j) (hZ : ∀ a : ℤ_[p], padicIntToOO p a ∈ j.range) (s : Finset (OO p)) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (φ : V →+* W) (io : W →+* OO p), Function.Injective io ∧
      io.comp φ = j ∧ (∀ x ∈ s, x ∈ io.range) ∧ IsAdicComplete ((maximalIdeal V).map φ) W := by
  let : Algebra V (OO p) := j.toAlgebra
  let : Algebra V (PadicAlgCl p) := ((OO p).subtype.comp j).toAlgebra
  have : IsScalarTower V (OO p) (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul V (PadicAlgCl p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp hj)
  have hint : ∀ x : OO p, IsIntegral V (x : PadicAlgCl p) := fun x => by
    obtain ⟨q, hq, h⟩ := isIntegral_padicIntToOO x
    have hl : q.map (padicIntToOO p) ∈ Polynomial.lifts j := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact hZ _
    obtain ⟨q', h1, -, h2⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hq.map _)
    have : IsIntegral V x := ⟨q', h2, by
      rw [Polynomial.eval₂_eq_eval_map]
      exact (congrArg (Polynomial.eval x) h1).trans ((Polynomial.eval_map _ _).trans h)⟩
    exact this.algebraMap (B := PadicAlgCl p)
  have : Algebra.IsAlgebraic V (PadicAlgCl p) := ⟨fun x => by
    rcases (OO p).mem_or_inv_mem x with h | h
    · exact (hint ⟨x, h⟩).isAlgebraic
    · exact IsAlgebraic.inv_iff.1 (hint ⟨_, h⟩).isAlgebraic⟩
  obtain ⟨W, hd, -, hc, hf, -, -, -, hs⟩ :=
    GlobalTheory.exists_complete_dvr_finite_subalgebra V (PadicAlgCl p) (s.image Subtype.val)
  have hW : ∀ w : W, (w : PadicAlgCl p) ∈ OO p := fun w => by
    have h1 : IsIntegral V (w : PadicAlgCl p) := (Algebra.IsIntegral.isIntegral (R := V) w).map W.val
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h1.tower_top (A := OO p))
    exact hy ▸ y.2
  refine ⟨W, inferInstance, inferInstance, algebraMap V W, W.val.toRingHom.codRestrict (OO p) hW,
    fun a b h => Subtype.ext (congrArg (fun y : OO p => (y : PadicAlgCl p)) h), RingHom.ext fun _ => rfl,
    fun x hx => ⟨⟨x, hs _ (Finset.mem_image_of_mem _ hx) (hint x)⟩, rfl⟩, hc⟩
end GlobalTheory.IntegralGt
