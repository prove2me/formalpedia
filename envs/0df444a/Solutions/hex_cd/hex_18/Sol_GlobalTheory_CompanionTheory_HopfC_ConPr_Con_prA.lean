-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.ConPr.Con_prA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:25.748661+00:00
-- url     : https://prove2.me/submissions/bcbbe2a4-2ade-4bf1-a89d-95f9a5055315

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMaps
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_Con_apply
import Theorems.hex_51.hex_ad.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_con_prA__51ad51
import Theorems.hex_5e.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq__cd724bc6c99f
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_79.hex_60.Thm_GlobalTheory_CompanionTheory_HopfC_prA_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ConPr
namespace GlobalTheory.CompanionTheory.HopfC.ConPr
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {p p' q : ℕ}
    [Finite (Fin (p + 1) ⥤ C)] [Finite (Fin (p' + 1) ⥤ C)] (Ξ' : Cn F p' →ₗ[R] R)
    (e : Fin (p + 1) →o Fin (p' + 1)) (B : Bi F p q) :
    Con F Ξ' q (prA F e B) = Con F (Ξ' ∘ₗ (pr F e).toLinearMap) q B := by
  funext b
  rw [Con_apply, Con_apply]
  simp only [prA_apply, tmap_id_eq']
  exact con_prA F Ξ' e _ (fun a ↦ B a b)
end GlobalTheory.CompanionTheory.HopfC.ConPr
