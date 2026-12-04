-- Prove2me | Theorems.hex_00.hex_d3.Thm_Formalism_IndefR_Eqv_embI_rat
-- name    : Formalism.IndefR.Eqv.embI_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:07:51.478049+00:00
-- url     : https://prove2.me/theorems/00d315ec-72ef-5fdf-b3f0-8a93ccced011
-- title:
--   Eqv: emb I rat
-- statement:
--   The Eqv construction uses the emb I rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L189-L192

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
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
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.embI_rat (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (g : Matrix (Fin r) (Fin S.rank) D.host.E) : embI S T C (g.map (incA D)) = ratW T S (C * g) := by sorry
