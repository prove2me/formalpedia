-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.val_pull_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:20:58.298839+00:00
-- url     : https://prove2.me/submissions/22387cc7-6fc5-445a-b2af-98963ce4d8a7

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_db.hex_a5.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
import Theorems.hex_7e.hex_75.Thm_GlobalTheory_ValConstOfPowEq_eval_pull_spec
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution {R C Γ₀ : Type} [CommRing R] [Field C] [Algebra R C]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation C Γ₀} (hv : v.Integers R)
    {U : (Spec (.of R)).Opens} (hU : ⊤ ≤ U)
    (h : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap R C)) ⁻¹ᵁ U) (x : Γ(Spec (.of R), U)ˣ) :
    v ((Scheme.ΓSpecIso (.of C)).hom.hom
      (res h (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) U x) : Γ(Spec (.of C), ⊤))) = 1 := by
  have e : res h (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) U x) =
      res (le_top : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap R C)) ⁻¹ᵁ ⊤)
        (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) ⊤ (res hU x)) :=
    (res_pullU_res' _ hU le_top x).symm
  exact (congrArg (fun w : Γ(Spec (.of C), ⊤)ˣ => v ((Scheme.ΓSpecIso (.of C)).hom.hom (w : Γ(Spec (.of C), ⊤)))) e).trans
    ((congrArg v (eval_pull_spec (R := R) (C := C) le_top (res hU x))).trans
      (hv.one_of_isUnit ((res hU x).isUnit.map _)))
end GlobalTheory.ValConstOfPowEq
