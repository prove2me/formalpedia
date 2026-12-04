-- Prove2me | Theorems.hex_0c.hex_1c.Thm_Formalism_IndefR_Fin_rat_of_perp
-- name    : Formalism.IndefR.Fin.rat_of_perp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:19.292818+00:00
-- url     : https://prove2.me/theorems/0c1c7867-dd36-57c2-bde1-185f86b4eeb6
-- title:
--   Fin: rat of perp
-- statement:
--   The Fin construction uses the rat of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L18-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L18-L100

import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology Filter
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fin.rat_of_perp (hψ : IsStdChar D ψ (-1)) (a : AF D.host.F)
    (ha : ∀ q : D.host.F, ψ (algebraMap D.host.F (AF D.host.F) q * a) = 1) :
    ∃ q : D.host.F, a = algebraMap D.host.F (AF D.host.F) q := by sorry
