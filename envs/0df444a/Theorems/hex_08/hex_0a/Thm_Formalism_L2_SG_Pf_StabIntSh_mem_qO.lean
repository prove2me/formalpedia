-- Prove2me | Theorems.hex_08.hex_0a.Thm_Formalism_L2_SG_Pf_StabIntSh_mem_qO
-- name    : Formalism.L2.SG.Pf.StabIntSh.mem_qO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:08.274204+00:00
-- url     : https://prove2.me/theorems/080a166c-b102-5b87-8c0a-6e0b8b8dd996
-- title:
--   Stab Int Sh: mem q O
-- statement:
--   The Stab Int Sh construction uses the mem q O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L189-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L189-L205

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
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
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA

theorem Formalism.L2.SG.Pf.StabIntSh.mem_qO (w : (D.s.atP p).Ep) :
    (∃ o ∈ (D.s.atP p).O, w = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp) * o) ↔
      (∃ t ∈ 𝒪[(D.s.atP p).Fp], (g.e w).1 = (g.q : (D.s.atP p).Fp) * t) ∧
        (∃ t ∈ 𝒪[(D.s.atP p).Fp], (g.e w).2 = (g.q : (D.s.atP p).Fp) * t) := by sorry
