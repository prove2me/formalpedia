-- Prove2me | solution 1 for GlobalTheory.HermTools.cnrm_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:52.133638+00:00
-- url     : https://prove2.me/submissions/b42a83f2-9625-457a-bbdb-313bcff170f2

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Theorems.hex_83.hex_bb.Thm_GlobalTheory_HermTools_csq_map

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
theorem _root_.solution (a : ι → K) (v : ι → V) : cnrm h σ (fun i => σ (a i)) v = h.nrm σ (∑ i, a i • v i) :=
  congrArg Real.sqrt (csq_map h σ a v)
end GlobalTheory.HermTools
