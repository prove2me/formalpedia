-- Prove2me | Theorems.hex_2b.hex_84.Thm_P2M_PositivityTheory_Rg_BcB_F_Choice_zpow_finsum__48119f6fc2b7
-- name    : P2M_PositivityTheory_Rg_BcB_F_Choice_zpow_finsum__48119f6fc2b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:30:58.34707+00:00
-- url     : https://prove2.me/theorems/2b84dc0a-dc73-5db6-85d0-d66df2805da7
-- title:
--   P2 M Positivity Theory Rg Bc B F Choice zpow finsum  48119f6fc2b7: P2 M Positivity Theory Rg Bc B F Choice zpow finsum  48119f6fc2b7
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Choice zpow finsum  48119f6fc2b7 construction uses the P2 M Positivity Theory Rg Bc B F Choice zpow finsum  48119f6fc2b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/UnitPowerEqResiduePower.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/UnitPowerEqResiduePower.lean#L28-L33

import Definitions.hex_53.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_Choice
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice

theorem P2M_PositivityTheory_Rg_BcB_F_Choice_zpow_finsum__48119f6fc2b7 {ι : Type} (u : ℂˣ) (s : Finset ι) (f : ι → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«Choice».«zpow_finsum'» := P2M_PositivityTheory_Rg_BcB_F_Choice_zpow_finsum__48119f6fc2b7
