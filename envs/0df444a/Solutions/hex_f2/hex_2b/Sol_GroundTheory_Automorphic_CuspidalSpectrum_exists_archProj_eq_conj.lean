-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_archProj_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:20:14.32182+00:00
-- url     : https://prove2.me/submissions/ba777957-2a92-4db6-9727-b32efa1714b6

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_archProj_eq
import Theorems.hex_56.hex_7e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_prodEquiv_conj_snd
import Theorems.hex_01.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_conj_unipGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {r : ℕ} (x : normOneGL K n) (P : UPos n r → 𝔸[K])
    (hP : ∀ p, (P p).2 = 0) :
    ∃ C : ArchUnits K n, archProj K n C = x⁻¹ * unipOne K n r P * x ∧
      (C : ArchMatrix K n) = 1 + conjArch K n (x : AdelicGLn.AdelicGL K n) P := by
  obtain ⟨C, hC1, hC2⟩ := exists_archProj_eq (g := x⁻¹ * unipOne K n r P * x)
    (prodEquiv_conj_snd (x : AdelicGLn.AdelicGL K n) P hP)
  refine ⟨C, hC1, ?_⟩
  rw [hC2]
  have h1 : ((x⁻¹ * unipOne K n r P * x : normOneGL K n) : AdelicGLn.AdelicGL K n) =
      (x : AdelicGLn.AdelicGL K n)⁻¹ * unipGL P * (x : AdelicGLn.AdelicGL K n) := rfl
  rw [h1, coe_conj_unipGL, map_add, map_one]
  rfl
end GroundTheory.Automorphic.CuspidalSpectrum
