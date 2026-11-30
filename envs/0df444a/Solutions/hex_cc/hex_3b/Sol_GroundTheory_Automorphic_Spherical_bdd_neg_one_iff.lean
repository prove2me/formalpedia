-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.bdd_neg_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:55:43.130414+00:00
-- url     : https://prove2.me/submissions/04f7b49c-4e27-4cac-b6eb-ec12726991e6

import Mathlib
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_b3.hex_72.Thm_GroundTheory_Automorphic_Spherical_mem_of_bdd
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {x : F} : Bdd F (-1) x ↔ π * x ∈ 𝒪[F] := by
  constructor
  · intro h
    refine mem_of_bdd ?_
    simpa using (bdd_zpow (F := F) 1).mul h
  · intro h
    have := (bdd_zpow (F := F) (-1)).mul (bdd_of_mem h)
    rwa [← mul_assoc, _root_.zpow_neg_one, inv_mul_cancel₀ (Cartan.uniformizer_ne_zero F), one_mul,
      add_zero] at this
end GroundTheory.Automorphic.Spherical
