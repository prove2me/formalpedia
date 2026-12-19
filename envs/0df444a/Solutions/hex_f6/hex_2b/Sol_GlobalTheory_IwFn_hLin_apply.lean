-- Prove2me | solution 1 for GlobalTheory.IwFn.hLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T02:51:18.157839+00:00
-- url     : https://prove2.me/submissions/b1d0ffc8-df38-4e21-9685-e24bfb541876

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IwahoriAdmissibleSet
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.TfJl ValuativeRel Matrix
open GlobalTheory GlobalTheory.IwFn
variable {G : Type} [Group G] {U : Subgroup G}
namespace GlobalTheory.IwFn
theorem _root_.solution {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → HeckeFn U) (g : G) :
    (hLin s c f).toFun g = ∑ i ∈ s, c i * (f i).toFun g := rfl
end GlobalTheory.IwFn
