-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConverseGL3NF.det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:18.60817+00:00
-- url     : https://prove2.me/submissions/cccc23e7-672b-4322-8688-8dd454b16533

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]
omit [NumberField K]
namespace GlobalTheory.CompanionTheory.ConverseGL3NF
theorem _root_.solution (γ : GL (Fin 2) K) : γ.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
end GlobalTheory.CompanionTheory.ConverseGL3NF
