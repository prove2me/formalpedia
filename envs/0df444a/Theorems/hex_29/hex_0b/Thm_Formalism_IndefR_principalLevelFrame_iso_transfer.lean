-- Prove2me | Theorems.hex_29.hex_0b.Thm_Formalism_IndefR_principalLevelFrame_iso_transfer
-- name    : Formalism.IndefR.principalLevelFrame.iso_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:10:49.657656+00:00
-- url     : https://prove2.me/theorems/290b3738-4e7f-5889-b756-2e7b63430266
-- title:
--   principal Level Frame: iso transfer
-- statement:
--   The principal Level Frame construction uses the iso transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L289-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelFrame.lean#L289-L320

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem Formalism.IndefR.principalLevelFrame.iso_transfer {π π' : Formalism.L2.NG.FinTyp L n} (hI : π.Iso π') {J' : Set (Formalism.AUTREP.GAf L n)}
    {χ' : Formalism.AUTREP.GAf L n → ℂ} {ι : Type} (s : Finset ι) (γ : ι → Formalism.AUTREP.GAf L n) (a : ℂ)
    {x : Formalism.AUTREP.GAf L n → ℂ} (hx : x ∈ π.S) (hx0 : x ≠ 0) (ht : IsTypeVec J' χ' x) (hh : heckeG s γ x = a • x) :
    ∃ y ∈ π'.S, y ≠ 0 ∧ IsTypeVec J' χ' y ∧ heckeG s γ y = a • y := by sorry
