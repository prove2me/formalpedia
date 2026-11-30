-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.u_mul_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:49:03.011451+00:00
-- url     : https://prove2.me/submissions/8a8e8665-8200-4213-afc1-e9307f8ed8b7

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
variable {F E : Type} [Field F] [Field E] [Algebra F E] {K : Type} [Field K] [Algebra F K]
namespace Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
theorem _root_.solution {α : E} {d : F} (hd : algebraMap F E d = α * α) :
    ((1 : K) ⊗ₜ[F] α) * ((1 : K) ⊗ₜ[F] α) = algebraMap K (K ⊗[F] E) (algebraMap F K d) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hd, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one (A := E) d,
    Algebra.algebraMap_eq_smul_one (A := K) d, ← TensorProduct.smul_tmul]
end Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
