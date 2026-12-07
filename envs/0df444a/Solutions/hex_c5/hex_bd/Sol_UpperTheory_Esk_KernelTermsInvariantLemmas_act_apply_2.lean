-- Prove2me | solution 2 for UpperTheory.Esk.KernelTermsInvariantLemmas.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:10.185045+00:00
-- url     : https://prove2.me/submissions/6dd42ab8-6265-46a4-b212-34ac487228f1

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
theorem solution (γ : GL (Fin 2) F) (z : X I) (v : I) : D.act γ z v = D.r v γ • z v := by 
  rfl
