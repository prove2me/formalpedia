-- Prove2me | solution 1 for GlobalTheory.LagrInvForm.symp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:29.147196+00:00
-- url     : https://prove2.me/submissions/b78e384b-5b48-47c5-aa2f-655dca530f78

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatLinearFunctional
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LagrInvForm
open MeasureTheory
namespace GlobalTheory.LagrInvForm
theorem _root_.solution {k : Type} [Field k] {κ : Type} [Fintype κ] (a b : (κ → k) × (κ → k)) :
    symp k κ a b = a.1 ⬝ᵥ b.2 - b.1 ⬝ᵥ a.2 := rfl
end GlobalTheory.LagrInvForm
