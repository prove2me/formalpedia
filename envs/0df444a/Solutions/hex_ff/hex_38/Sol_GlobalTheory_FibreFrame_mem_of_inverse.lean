-- Prove2me | solution 1 for GlobalTheory.FibreFrame.mem_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:50:40.955546+00:00
-- url     : https://prove2.me/submissions/b99bacc0-d1a1-4600-abdd-43519e3f0f0c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
open GlobalTheory GlobalTheory.FibreFrame
variable {K R : Type} [CommRing K] [CommRing R] {X Z S : Scheme.{0}} {L : LB Z} {m : ℕ}
namespace GlobalTheory.FibreFrame
theorem _root_.solution {k F : Type} [Field k] [Field F] [Algebra k F] (M : IntermediateField k F) {n N : ℕ}
    {g : Fin N → Fin n → F} {c : Fin n → Fin N → F} (hg : ∀ i a, g i a ∈ M)
    (h₁ : ∀ a b, ∑ i, c a i * g i b = (Pi.single a 1 : Fin n → F) b)
    (h₂ : ∀ i l, ∑ a, g i a * c a l = (Pi.single i 1 : Fin N → F) l) (a : Fin n) (l : Fin N) : c a l ∈ M := by
  obtain ⟨pr, hpr⟩ := (Algebra.linearMap M F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap M F).injective)
  have h0 : ∀ x : M, pr x = x := fun x => LinearMap.congr_fun hpr x
  have h₃ : ∀ b, ∑ i, (pr (c a i) : F) * g i b = (Pi.single a 1 : Fin n → F) b := fun b => by
    have e : ∀ i, c a i * g i b = (⟨_, hg i b⟩ : M) • c a i := fun i => mul_comm _ _
    have := congrArg (fun x => (pr x : F)) (h₁ a b)
    simp only [e, map_sum, map_smul, smul_eq_mul] at this
    have e' : (pr ((Pi.single a 1 : Fin n → F) b) : F) = (Pi.single a 1 : Fin n → F) b := by
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same]
        exact congrArg Subtype.val (h0 1)
      · rw [Pi.single_eq_of_ne hb, map_zero]
        rfl
    rw [← e', ← this, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have : c a l = pr (c a l) := by
    calc c a l = ∑ b, (∑ i, (pr (c a i) : F) * g i b) * c b l := by simp [h₃, Pi.single_apply]
      _ = ∑ i, (pr (c a i) : F) * ∑ b, g i b * c b l := by
        simp only [Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
        exact Finset.sum_comm
      _ = pr (c a l) := by simp [h₂, Pi.single_apply]
  rw [this]
  exact (pr _).2
end GlobalTheory.FibreFrame
