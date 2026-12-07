-- Prove2me | solution 1 for GlobalTheory.TrueGeo.OfModel.w_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:48:54.710965+00:00
-- url     : https://prove2.me/submissions/eb126fc5-a0bf-42ec-b9df-a4a28791f2b8

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_TrueGeo_OfModel_valAt_fnOf
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_TrueGeo_OfModel_eval_pull
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_TrueGeo_OfModel_w_unit
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_TrueGeo_OfModel_le_chart
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfModel
variable {F : Type} [Field F] [NumberField F]
variable {Y : Var F} (M : TrueGeo.Model Y) (B : LB M.X)
namespace GlobalTheory.TrueGeo.OfModel
theorem _root_.solution {Δ : Y.Dv} {r : (B.pull M.j).ι → Y.Fnˣ} (hr : Presents Δ (B.pull M.j) r)
    {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ M.X)
    (h : spMap e.O.subtype ≫ yt = y.1 ≫ M.j) {i i' : (B.pull M.j).ι} (hi : ⊤ ≤ yt ⁻¹ᵁ B.U (i PUnit.unit))
    (hi' : ⊤ ≤ yt ⁻¹ᵁ B.U (i' PUnit.unit)) :
    e.w (valAt y.1 (((eqn Δ (below y.1))⁻¹ * r i : Y.Fnˣ) : Y.Fn)) =
      e.w (valAt y.1 (((eqn Δ (below y.1))⁻¹ * r i' : Y.Fnˣ) : Y.Fn)) := by
  have h₁ : ⊤ ≤ y.1 ⁻¹ᵁ ((B.pull M.j).U i ⊓ (B.pull M.j).U i') :=
    fun x hx => ⟨le_chart M B e y yt h hi hx, le_chart M B e y yt h hi' hx⟩
  have h₂ : below y.1 ∈ (B.pull M.j).U i ⊓ (B.pull M.j).U i' := h₁ trivial
  have h₃ : ⊤ ≤ yt ⁻¹ᵁ (B.U (i PUnit.unit) ⊓ B.U (i' PUnit.unit)) := fun x hx => ⟨hi hx, hi' hx⟩
  have l : (B.pull M.j).U i ⊓ (B.pull M.j).U i' ≤ M.j ⁻¹ᵁ (B.U (i PUnit.unit) ⊓ B.U (i' PUnit.unit)) :=
    fun x hx => ⟨Set.mem_iInter.1 hx.1 PUnit.unit, Set.mem_iInter.1 hx.2 PUnit.unit⟩
  have hg : ((B.pull M.j).g i i').val =
      (M.j.appLE _ _ l).hom (B.g (i PUnit.unit) (i' PUnit.unit)).val := by
    have : (B.pull M.j).g i i' = res l (pullU M.j _ (B.g (i PUnit.unit) (i' PUnit.unit))) := by
      change ∏ _k : PUnit, _ = _
      exact (Fintype.prod_unique _).trans (zpow_one _)
    rw [this]
    rfl
  have hu : RegAt (below y.1) (((eqn Δ (below y.1))⁻¹ * r i' : Y.Fnˣ) : Y.Fn) := by
    have := ((Δ.exists_isEqn (below y.1)).choose_spec.iff_unitAt.1 (hr.isEqn i' _ h₂.2)).regAt
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul] at this
  have e₁ : (((eqn Δ (below y.1))⁻¹ * r i : Y.Fnˣ) : Y.Fn) =
      fnOf _ (gen_mem h₂) ((B.pull M.j).g i i').val * (((eqn Δ (below y.1))⁻¹ * r i' : Y.Fnˣ) : Y.Fn) := by
    rw [Units.val_mul, Units.val_mul, hr.isRatSec i i' (gen_mem h₂), mul_left_comm]
  rw [e₁, valAt_mul _ (regAt_fnOf h₂ _ _) hu, valAt_fnOf _ h₂ h₁, hg, eval_pull _ _ _ yt h l h₁ h₃, map_mul]
  exact (congrArg (· * _) (w_unit e ((Units.isUnit _).map _))).trans (one_mul _)
end GlobalTheory.TrueGeo.OfModel
