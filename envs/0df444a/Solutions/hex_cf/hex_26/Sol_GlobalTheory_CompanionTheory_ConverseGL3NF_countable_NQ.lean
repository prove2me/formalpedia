-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConverseGL3NF.countable_NQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:48.710512+00:00
-- url     : https://prove2.me/submissions/cf78a75d-1e9b-486b-819b-a55837c68dbe

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
import Theorems.hex_e6.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_GL2__7d662d46f79b
import Theorems.hex_a9.hex_06.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_field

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
namespace GlobalTheory.CompanionTheory.ConverseGL3NF
theorem _root_.solution : Countable (NQ K) :=
  haveI : Countable K := countable_field
  haveI : Countable (GL (Fin 2) K) := countable_GL2'
  inferInstance
end GlobalTheory.CompanionTheory.ConverseGL3NF
