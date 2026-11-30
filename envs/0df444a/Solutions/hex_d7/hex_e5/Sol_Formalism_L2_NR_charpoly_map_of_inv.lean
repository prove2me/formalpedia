-- Prove2me | solution 1 for Formalism.L2.NR.charpoly_map_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:35:59.017842+00:00
-- url     : https://prove2.me/submissions/ee18f6b9-3e52-4280-8d0e-60017bc5feb2

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Theorems.hex_ee.hex_b0.Thm_Formalism_L2_NR_charpoly_GL_inv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]
namespace Formalism.L2.NR
theorem _root_.solution {L : Type} [Field L] {n : ℕ} (f : K →+* L) (g : GL (Fin n) K) (s : Multiset L)
    (hs : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.map f = (s.map fun μ => X - C μ).prod) :
    ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly.map f = (s.map fun μ => X - C μ⁻¹).prod := by
  let g' : GL (Fin n) L := Units.map (f.mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) L).toMonoidHom g
  have hg : g'⁻¹ = Units.map (f.mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) L).toMonoidHom g⁻¹ :=
    (map_inv _ g).symm
  have h1 : ((g'⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).charpoly = (s.map fun μ => X - C μ).prod := by
    rw [hg, Units.coe_map]
    show (f.mapMatrix ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).charpoly = _
    rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, hs]
  have h2 := charpoly_GL_inv g'⁻¹ s h1
  rw [inv_inv] at h2
  rw [← h2, ← Matrix.charpoly_map]
  rfl
end Formalism.L2.NR
