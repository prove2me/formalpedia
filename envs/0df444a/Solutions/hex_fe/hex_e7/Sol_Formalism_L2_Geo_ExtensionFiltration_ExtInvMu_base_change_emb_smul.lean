-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.base_change_emb_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:51:34.239459+00:00
-- url     : https://prove2.me/submissions/0dd4b137-9016-4f6d-b6f2-74c6492fd2c6

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution (A : HLat K) (r : 𝓞 K) (x : A.V) :
    e1 K' A (r • x) = algebraMap (𝓞 K) (𝓞 K') r • e1 K' A x := by
  show (1 : K') ⊗ₜ[K] (r • x) =
    (algebraMap (𝓞 K') K' (algebraMap (𝓞 K) (𝓞 K') r)) • ((1 : K') ⊗ₜ[K] x)
  rw [← algebraMap_smul K r x, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
  rfl
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
