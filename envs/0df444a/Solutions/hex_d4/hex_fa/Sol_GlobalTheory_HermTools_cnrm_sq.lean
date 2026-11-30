-- Prove2me | solution 1 for GlobalTheory.HermTools.cnrm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:28:10.07888+00:00
-- url     : https://prove2.me/submissions/ffff81ee-4a5a-4509-9b5f-dba84054aac2

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_HermTools_csq_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable (h : HermFam K V) (σ : K →+* ℂ) {ι : Type*} [Fintype ι]
namespace GlobalTheory.HermTools
theorem _root_.solution (c : ι → ℂ) (v : ι → V) : cnrm h σ c v ^ 2 = csq h σ c v := Real.sq_sqrt (csq_nonneg h σ c v)
end GlobalTheory.HermTools
