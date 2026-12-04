-- Prove2me | Theorems.hex_1a.hex_1c.Thm_GlobalTheory_FunObj_CosSB_isSmall_of_mem_hatMx
-- name    : GlobalTheory.FunObj.CosSB.isSmall_of_mem_hatMx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:26:53.812378+00:00
-- url     : https://prove2.me/theorems/1a1c9510-1dec-598c-870a-5c628041c1b4
-- title:
--   Cos SB: is Small of mem hat Mx
-- statement:
--   The Cos SB construction uses the is Small of mem hat Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorSmallCosetHalfIsSchwartzBruhat.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorSmallCosetHalfIsSchwartzBruhat.lean#L91-L99

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhat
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosSB
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV GlobalTheory.LatVac
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.FunObj.CosSB.isSmall_of_mem_hatMx {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)}
    (hS : IsFrame βS ΛS) (hT : IsFrame βT ΛT) (P : Finset (Pl D.host.E)) (n : ℕ) {u : WO S T}
    (hu : u ∈ hatMx ((∏ w ∈ P, w.asIdeal ^ n) • homLat ΛS ΛT)) : IsSmall P βT βS n u := by sorry
