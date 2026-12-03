-- Prove2me | solution 1 for Formalism.L2.Col.tmul_mem_eigAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:03:07.582079+00:00
-- url     : https://prove2.me/submissions/9bbbdb1f-c585-4495-8be4-e54d22cf699a

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_56.hex_f1.Thm_Formalism_L2_Col_pow_sub_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution {x : I → K} {v : V} (hv : v ∈ eigAt op x) :
    (1 : L) ⊗ₜ[K] v ∈ eigAt (opL L op) (fun i => algebraMap K L (x i)) := by
  rw [eigAt, Submodule.mem_iInf]
  intro i
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 (eigAt_le op x i hv)
  rw [mem_maxGenEigenspace]
  exact ⟨k, by rw [Formalism.L2.Col.opL, pow_sub_tmul, hk, TensorProduct.tmul_zero]⟩
end Formalism.L2.Col
