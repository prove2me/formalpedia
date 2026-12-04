-- Prove2me | solution 1 for Formalism.L2.Ker.KS.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:21.429921+00:00
-- url     : https://prove2.me/submissions/66a5bae8-0f9c-4d30-9b88-7f87236d3405

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_73.hex_bc.Thm_Formalism_L2_Ker_conj_mem_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {D : D7}
namespace Formalism.L2.Ker.KS
theorem _root_.solution (a : 𝓞 D.host.K) :
    ∃ b : 𝓞 D.host.K, ((b : D.host.K) : D.host.E) = D.host.conj ((a : D.host.K) : D.host.E) := by
  have hi : IsIntegral ℤ (D.host.conj ((a : D.host.K) : D.host.E)) := by
    have h1 : IsIntegral ℤ ((a : D.host.K) : D.host.E) :=
      map_isIntegral_int (algebraMap D.host.K D.host.E) (NumberField.RingOfIntegers.isIntegral_coe a)
    exact map_isIntegral_int D.host.conj.toRingEquiv.toRingHom h1
  have hk : IsIntegral ℤ (⟨D.host.conj ((a : D.host.K) : D.host.E), conj_mem_K D.host (a : D.host.K)⟩ : D.host.K) :=
    (isIntegral_algebraMap_iff (A := D.host.K) (B := D.host.E) (algebraMap D.host.K D.host.E).injective).1 hi
  exact ⟨⟨_, hk⟩, rfl⟩
end Formalism.L2.Ker.KS
