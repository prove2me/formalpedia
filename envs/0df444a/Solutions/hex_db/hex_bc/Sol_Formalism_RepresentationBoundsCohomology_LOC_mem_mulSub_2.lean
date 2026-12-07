-- Prove2me | solution 2 for Formalism.RepresentationBoundsCohomology.LOC.mem_mulSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:22.367624+00:00
-- url     : https://prove2.me/submissions/28c2eee3-f696-4448-acdd-5dbf5fd74318

import Definitions.hex_b0.hex_c4.Def_Formalism_WachLatticeTwists_LatticeDualFibres_Statement
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_ae.hex_97.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEqKerAddRange
import Definitions.hex_62.hex_d1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_LatticeDualProofs_QuotLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism.NG (KO annih)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LOC
open Module
variable {O : Type u} [CommRing O]
theorem solution {a : O} {M : Type u} [AddCommGroup M] [Module O M] (x : M) :
    x ∈ mulSub a M ↔ ∃ m, a • m = x := by 
  exact Iff.rfl
