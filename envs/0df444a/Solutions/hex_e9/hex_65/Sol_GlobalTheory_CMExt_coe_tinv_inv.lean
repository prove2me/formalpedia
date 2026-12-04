-- Prove2me | solution 1 for GlobalTheory.CMExt.coe_tinv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:08.165541+00:00
-- url     : https://prove2.me/submissions/2b48bbd6-56f1-4e30-b713-6cdcaba6cae4

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryExtensionOfCmTypeFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMExt
namespace GlobalTheory.CMExt
theorem _root_.solution {n : ℕ} {K : Type} [Field K] (A : GL (Fin n) K) :
    (((tinv A)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.transpose ((A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl
end GlobalTheory.CMExt
