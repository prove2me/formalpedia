-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.mem_cImage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:45.870195+00:00
-- url     : https://prove2.me/submissions/3057126e-4a86-4730-b146-3c9a7971a04a

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_42.hex_09.Def_ReciprocityTheory_SemistableReduction_SemiDegCB
import Definitions.hex_5e.hex_7d.Def_Lemmata_MiscLemmasR_Imports
import Definitions.hex_e7.hex_a9.Def_ReciprocityTheory_SemistableReduction_SemiDegCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiDegIdx
open NumberField Matrix
open scoped nonZeroDivisors
theorem solution {K : Type} [Field K] [NumberField K] (c : K →+* K) (C : Submodule (𝓞 K) K)
    {x : K} : x ∈ cImage c C ↔ c x ∈ C := by 
  exact Iff.rfl
