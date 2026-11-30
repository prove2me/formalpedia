-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.mem_unitaryPoints_of_diagGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:37.037769+00:00
-- url     : https://prove2.me/submissions/9abd453a-45e5-4614-bfd0-2bf0ae23b6b8

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_7a.hex_2f.Thm_GroundTheory_Automorphic_Anisotropic_baseMatrix_baseMap
import Theorems.hex_c6.hex_d7.Thm_GroundTheory_Automorphic_Anisotropic_cstar_mul_baseMatrix_map
import Theorems.hex_cc.hex_2e.Thm_GroundTheory_Automorphic_Anisotropic_baseMap_ofId_injective
import Theorems.hex_ff.hex_17.Thm_GroundTheory_Automorphic_Anisotropic_diagGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable [NumberField K]
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {m : GL ι (K ⊗[K] E)}
    (hm : diagGL (Algebra.ofId K 𝔸[K]) m ∈ unitaryPoints K E H 𝔸[K]) : m ∈ unitaryPoints K E H K := by
  have hm' : cstar ((diagGL (Algebra.ofId K 𝔸[K]) m : GL ι (𝔸[K] ⊗[K] E)) : Matrix ι ι _) *
      baseMatrix K H 𝔸[K] * (diagGL (Algebra.ofId K 𝔸[K]) m : Matrix ι ι _) =
      baseMatrix K H 𝔸[K] := hm
  show cstar (m : Matrix ι ι (K ⊗[K] E)) * baseMatrix K H K * m = baseMatrix K H K
  rw [diagGL_val, ← cstar_mul_baseMatrix_map, ← baseMatrix_baseMap H (Algebra.ofId K 𝔸[K])] at hm'
  exact Matrix.map_injective baseMap_ofId_injective hm'
end GroundTheory.Automorphic.Anisotropic
