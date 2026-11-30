-- Prove2me | Theorems.hex_07.hex_4d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnramifiedCharacter_isLatVac_at_of_all
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.isLatVac_at_of_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:34.622546+00:00
-- url     : https://prove2.me/theorems/074d2195-26c9-55f0-a98e-0c7b00199ae5
-- title:
--   Unramified Character: is Lat Vac at of all
-- statement:
--   The Unramified Character construction uses the is Lat Vac at of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnramifiedCharacter.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnramifiedCharacter.lean#L54-L62

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.isLatVac_at_of_all {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {LS : Set (Fin S.rank → D.host.E)}
    {LT : Set (Fin T.rank → D.host.E)} {f : WO S T → ℂ}
    (hf : IsLatVac (heisO ψ S T) (latO S T LS LT fun _ => True) f) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    IsLatVac (heisO ψ S T) (latO S T LS LT fun w => w = v) f := by sorry
