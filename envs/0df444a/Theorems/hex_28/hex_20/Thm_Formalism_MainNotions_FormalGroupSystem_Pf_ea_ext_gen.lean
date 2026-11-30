-- Prove2me | Theorems.hex_28.hex_20.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_ext_gen
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:06.390012+00:00
-- url     : https://prove2.me/theorems/2820c726-d809-5c5e-8b1e-f7847c9bd3f6
-- title:
--   Pf: ea ext gen
-- statement:
--   The Pf construction uses the ea ext gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L15-L43

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext_gen {Kc : Type} [Field Kc] (Oc : Subring Kc) (hval : ∀ x : Kc, x ∈ Oc ∨ x⁻¹ ∈ Oc) (K' : Type)
    [Field K'] [Algebra Kc K'] :
    ∃ R' : Subring K', (∀ x : K', x ∈ R' ∨ x⁻¹ ∈ R') ∧ ∀ x : Kc, algebraMap Kc K' x ∈ R' ↔ x ∈ Oc := by sorry
