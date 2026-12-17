-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Deg.inter_eq_of_divIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:21.813611+00:00
-- url     : https://prove2.me/submissions/2818b867-9772-4cad-8894-4b1254655f16

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDominantPullbackWithClass
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIso
import Theorems.hex_44.hex_80.Thm_GlobalTheory_ShFam_GalCarry_Deg_eq_pullback_add
import Theorems.hex_39.hex_4e.Thm_GlobalTheory_ShFam_GalCarry_Deg_topSelf_pull
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_Cartier_DomPull_presents_pullback
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_Cartier_toPic_principal
import Theorems.hex_95.hex_31.Thm_GlobalTheory_ProjVar_Var_inter_eq_of_toPic_eq
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Deg
open GlobalTheory.CechPic GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {F : Type} [Field F] {Y Y' : Var F}
namespace GlobalTheory.ShFam.GalCarry.Deg
theorem _root_.solution : ∀ (F : Type) [Field F] (Y Y' : Var F) (Δ : Y.Dv) (Δ' : Y'.Dv) (φ : Y.X ≅ Y'.X)
    (ψ : Y'.Fn →+* Y.Fn) (u : Y.Fnˣ), DivIso Δ Δ' φ ψ u → Y.inter (fun _ => Δ) = Y'.inter (fun _ => Δ') := by
  intro F _ Y Y' Δ Δ' φ ψ u h
  have e : toPic Δ = cls _ (DomPull.presents_pullback φ.hom Δ').isLB := by
    rw [eq_pullback_add h, map_add, toPic_principal, add_zero]
    exact (DomPull.presents_pullback φ.hom Δ').toPic_eq
  rw [Var.inter_eq_of_toPic_eq (fun _ => (DomPull.presents_pullback φ.hom Δ').isLB) fun _ => e, Var.inter_const,
    ← h.2.2.1]
  exact topSelf_pull φ h.1 (isLB_toLB Δ') Y.dim
end GlobalTheory.ShFam.GalCarry.Deg
