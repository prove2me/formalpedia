-- Prove2me | Theorems.hex_03.hex_c3.Thm_Formalism_IndefR_Eqv_f_embI_periodic
-- name    : Formalism.IndefR.Eqv.f_embI_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:05:43.355097+00:00
-- url     : https://prove2.me/theorems/03c3c478-66f4-5aa3-b1e3-e25ccedc89b7
-- title:
--   Eqv: f emb I periodic
-- statement:
--   The Eqv construction uses the f emb I periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L194-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RedLem.lean#L194-L207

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

theorem Formalism.IndefR.Eqv.f_embI_periodic (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {r : ℕ}
    {C : Matrix (Fin T.rank) (Fin r) D.host.E} (hC : IsIsoFrame T C) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (γ : ratMx D r S.rank) (a : Mx D r S.rank) : f (embI S T C (γ +ᵥ a)) = f (embI S T C a) := by sorry
