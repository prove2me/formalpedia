-- Prove2me | Theorems.hex_0b.hex_42.Thm_Formalism_IndefR_Eqv_PhiM_add
-- name    : Formalism.IndefR.Eqv.PhiM_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:30.670114+00:00
-- url     : https://prove2.me/theorems/0b4267e1-18a6-5db0-92a3-a9fb17eccfef
-- title:
--   Eqv: Phi M add
-- statement:
--   The Eqv construction uses the Phi M add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FDMSubCompact.lean#L18-L19

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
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
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.PhiM_add (m n : ℕ) (x y : Mx D m n) (i j k) : PhiM m n (x + y) i j k = PhiM m n x i j k + PhiM m n y i j k := by sorry
