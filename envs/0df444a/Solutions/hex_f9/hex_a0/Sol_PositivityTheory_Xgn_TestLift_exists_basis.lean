-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLift.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:02.63946+00:00
-- url     : https://prove2.me/submissions/e3d2f4c4-3e94-4bc8-8045-a315b78703ed

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLift
open PositivityTheory.Xgn.A_graph_restrict_bc GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] {RC : Subalgebra o C}
  {v : Valuation C NNReal}
namespace PositivityTheory.Xgn.TestLift
theorem _root_.solution (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) {V : Type} [AddCommGroup V] [Module C V] {r : ℕ}
    {L : AddSubgroup V} (h : LocFree RC r L) :
    ∃ e : Module.Basis (Fin r) C V, ∀ x, x ∈ L ↔ ∀ k, e.repr x k ∈ RC := by
  obtain ⟨hst, k, f, c, hf, hc, hsum, hb⟩ := h
  obtain ⟨l, hl⟩ : ∃ l, v (f l) = 1 := by
    by_contra hne
    push Not at hne
    have : v (∑ l, c l * f l) < 1 := by
      refine v.map_sum_lt one_ne_zero fun l _ => ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((hv _).1 (hc l)) zero_le
        (lt_of_le_of_ne ((hv _).1 (hf l)) (hne l))
    rw [hsum, map_one] at this
    exact lt_irrefl _ this
  have hf0 : f l ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨b, hli, hsp, hb⟩ := hb l
  refine ⟨Module.Basis.mk hli hsp.ge, fun x => ?_⟩
  have h₁ : (∃ n : ℕ, f l ^ n • x ∈ L) ↔ x ∈ L := by
    refine ⟨fun ⟨n, hn⟩ => ?_, fun hx => ⟨0, by simpa using hx⟩⟩
    have := hst (f l ^ n)⁻¹ ((hv _).2 (by simp [hl])) _ hn
    rwa [inv_smul_smul₀ (pow_ne_zero _ hf0)] at this
  have h₂ : ∀ t : C, (∃ n : ℕ, f l ^ n * t ∈ RC) ↔ t ∈ RC := fun t => by
    simp [hv, hl]
  rw [← h₁, hb]
  simp only [h₂]
  constructor
  · rintro ⟨a, ha, rfl⟩ q
    have := (Module.Basis.mk hli hsp.ge).repr_sum_self a
    simp only [Module.Basis.coe_mk] at this
    rw [this]
    exact ha q
  · intro ha
    refine ⟨_, ha, ?_⟩
    have := (Module.Basis.mk hli hsp.ge).sum_repr x
    simp only [Module.Basis.coe_mk] at this
    exact this.symm
end PositivityTheory.Xgn.TestLift
