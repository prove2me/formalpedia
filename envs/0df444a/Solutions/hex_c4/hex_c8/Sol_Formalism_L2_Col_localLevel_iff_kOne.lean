-- Prove2me | solution 1 for Formalism.L2.Col.localLevel_iff_kOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:34:00.555781+00:00
-- url     : https://prove2.me/submissions/814bdd98-05da-49da-99de-317a12399239

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Theorems.hex_8a.hex_39.Thm_Formalism_L2_Col_thk_Row
import Theorems.hex_62.hex_10.Thm_Formalism_L2_Col_thk_inv
import Theorems.hex_60.hex_0c.Thm_Formalism_L2_Col_thk_K_of_Row
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_29.hex_ef.Thm_Formalism_L2_Col_levLoc_eq_stabFun
import Theorems.hex_25.hex_b5.Thm_Formalism_L2_Col_rll_Row_of_stabFun
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_92.hex_87.Thm_Formalism_L2_Col_rll_mem_levLoc_of_Row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E)) (H : Subgroup (GLG E n SG)) {π : 𝓞 E}
  (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution (hG : v ∉ plUnder F SG) (g : GL (Fin n) Rv) :
    g ∈ levLoc hc n ST SG H v ↔
      (g ∈ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST) ∧
        ∀ y ∈ Formalism.L2.Herm.locL v (Submodule.span (𝓞 E)
            (dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))),
          (g : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y ∈ Formalism.L2.Herm.locL v (baseLb E n ST)) := by
  have eD : Formalism.L2.Herm.locL v (Submodule.span (𝓞 E)
      (dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))) =
      Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := rll_dualV_eq hc n v h
  constructor
  · intro hg
    have hg' := hg
    rw [levLoc_eq_stabFun hc n SG H v h hG] at hg'
    obtain ⟨hL, hF⟩ := hg'
    refine ⟨hL, fun y hy => ?_⟩
    have r1 := rll_Row_of_stabFun hc n v h hL.2 hF
    have r2 := rll_Row_of_stabFun hc n v h (Subgroup.inv_mem _ hL.2) (Subgroup.inv_mem _ hF)
    rw [rll_baseLb_eq n h]
    exact thk_K_of_Row hc n v h hL.1 r1 r2 y (eD ▸ hy)
  · rintro ⟨hL, hK⟩
    have hK' : ∀ y ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
        (g : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹) := by
      intro y hy
      rw [← rll_baseLb_eq n h]
      exact hK y (eD.symm ▸ hy)
    exact rll_mem_levLoc_of_Row hc n SG H v h hG hL.1 (thk_Row n v h hL.2 hK')
      (thk_Row n v h (Subgroup.inv_mem _ hL.2) (thk_inv n v h hL.2 hK'))
end Formalism.L2.Col
