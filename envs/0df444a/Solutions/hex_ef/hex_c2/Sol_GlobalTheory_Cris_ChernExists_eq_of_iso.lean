-- Prove2me | solution 1 for GlobalTheory.Cris.ChernExists.eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:12:33.431644+00:00
-- url     : https://prove2.me/submissions/35226621-7eb3-42a9-b12d-25ec990e418b

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_Cris_ChernExists_mk_eq_mk
import Theorems.hex_9f.hex_aa.Thm_GlobalTheory_Cris_ChernExists_evalAt_spMap
import Theorems.hex_41.hex_74.Thm_GlobalTheory_Cris_ChernExists_evU_iso
import Theorems.hex_a6.hex_d4.Thm_GlobalTheory_Cris_ChernExists_coarsen_pull2
import Theorems.hex_bb.hex_15.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_class
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_d8.hex_15.Thm_GlobalTheory_T_crystalline_H2_small_cover_bijective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)
namespace GlobalTheory.Cris.ChernExists
theorem _root_.solution {L M : LB X} (hL : L.IsLB) (hM : M.IsLB) (h : LBIso L M) {z z' : Cris.H2 γ s}
    (hz : IsChern γ s L z) (hz' : IsChern γ s M z') : z' = z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi, u, ℓ, h1, h2, h3⟩ := hz
  obtain ⟨i', hi', u', ℓ', h1', h2', h3'⟩ := hz'
  let U : M.ι × L.ι → X.Opens := fun p ↦ M.U p.1 ⊓ L.U p.2
  have hU : ⨆ p, U p = ⊤ := by
    rw [iSup_prod]
    simp only [U, ← inf_iSup_eq, hL.cover, inf_top_eq, hM.cover]
  let n := coarsen (γ := γ) (s := s) L.U U fun p ↦ ⟨p.2, inf_le_right⟩
  let n' := coarsen (γ := γ) (s := s) M.U U fun p ↦ ⟨p.1, inf_le_left⟩
  refine (GlobalTheory.T.crystalline_H2_small_cover_bijective R I γ X s _ U hU).1 ?_
  rw [← coarsen_pull2 L.U U (fun p ↦ ⟨p.2, inf_le_right⟩) z,
    ← coarsen_pull2 M.U U (fun p ↦ ⟨p.1, inf_le_left⟩) z', h3, h3', CoefMap.pullCohomologyTwo_class,
    CoefMap.pullCohomologyTwo_class]
  refine mk_eq_mk (IsSmall γ s U).ι (fun T T' φ ↦ u _ _ (n.G.map φ)) (fun T T' φ ↦ u' _ _ (n'.G.map φ))
    _ _ (fun T ↦ (evU T.obj.x (M.U (i' (n'.G.obj T)) ⊓ L.U (i (n.G.obj T)))
      (le_inf (hi' (n'.G.obj T)) (hi (n.G.obj T))) (w.s (i' (n'.G.obj T), i (n.G.obj T)))).val)
    (fun T ↦ Units.isUnit _) (fun T T' φ ↦ ?_) (fun T T' φ ↦ ?_)
    (fun T T' T'' φ ψ ↦ h2 _ _ _ (n.G.map φ) (n.G.map ψ))
    (fun T T' T'' φ ψ ↦ h2' _ _ _ (n'.G.map φ) (n'.G.map ψ))
  · exact (h1 _ _ (n.G.map φ)).symm ▸ (Units.isUnit _).map _
  · have e := congrArg Units.val (evU_iso T'.obj.x hw (hi (n.G.obj T'))
      (φ.hom.le_preimage (hi (n.G.obj T))) (hi' (n'.G.obj T')) (φ.hom.le_preimage (hi' (n'.G.obj T))))
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg₂ (· * ·) (h1' _ _ (n'.G.map φ))
        (evalAt_spMap φ.hom.φ₀ T.obj.x T'.obj.x φ.hom.pt _ _ _)
    · exact congrArg₂ (· * ·) rfl (h1 _ _ (n.G.map φ)).symm
end GlobalTheory.Cris.ChernExists
