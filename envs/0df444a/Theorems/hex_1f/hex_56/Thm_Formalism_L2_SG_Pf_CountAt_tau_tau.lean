-- Prove2me | Theorems.hex_1f.hex_56.Thm_Formalism_L2_SG_Pf_CountAt_tau_tau
-- name    : Formalism.L2.SG.Pf.CountAt.tau_tau
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:25.339554+00:00
-- url     : https://prove2.me/theorems/1f56b446-8b71-5355-be50-1522dbc13b7f
-- title:
--   Count At: tau tau
-- statement:
--   The Count At construction uses the tau tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TauTau.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TauTau.lean#L40-L48

import Mathlib
import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_14.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerFix
import Definitions.hex_1d.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauTau
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.ProdE Formalism.L2.SG.Pf.ProdEP2Cut
  Formalism.L2.SG.Pf.ProdEP2Core
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)

theorem Formalism.L2.SG.Pf.CountAt.tau_tau (x : GG p) : tau p (tau p x) = x := by sorry
