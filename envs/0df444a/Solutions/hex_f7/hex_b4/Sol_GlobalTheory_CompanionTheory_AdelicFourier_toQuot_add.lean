-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicFourier.toQuot_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:33.057494+00:00
-- url     : https://prove2.me/submissions/81f0a16c-e2a7-4106-9042-97814de80771

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_cd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementarySubgroupInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.CompactAbelianFourier
open scoped NumberField.AdeleRing ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFourier
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GlobalTheory.CompanionTheory.AdelicFourier
theorem _root_.solution (x y : ι → 𝔸[K]) : toQuot (x + y) = toQuot x * toQuot y := rfl
end GlobalTheory.CompanionTheory.AdelicFourier
