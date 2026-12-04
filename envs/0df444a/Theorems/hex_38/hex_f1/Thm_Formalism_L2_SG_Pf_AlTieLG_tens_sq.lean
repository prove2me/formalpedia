-- Prove2me | Theorems.hex_38.hex_f1.Thm_Formalism_L2_SG_Pf_AlTieLG_tens_sq
-- name    : Formalism.L2.SG.Pf.AlTieLG.tens_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:28.038149+00:00
-- url     : https://prove2.me/theorems/38f1a839-20f2-5501-b38e-e58473b093cc
-- title:
--   Al Tie LG: tens sq
-- statement:
--   The Al Tie LG construction uses the tens sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L597-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L597-L606

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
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
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {p : PlF D} {θ : D.host.E} {c tr nm : 𝓞 D.host.F}

theorem Formalism.L2.SG.Pf.AlTieLG.tens_sq (h : ThetaAt p θ c tr nm) :
    ((1 : p.adicCompletion D.host.F) ⊗ₜ[D.host.F] θ) * ((1 : p.adicCompletion D.host.F) ⊗ₜ[D.host.F] θ) =
      (1 : p.adicCompletion D.host.F) ⊗ₜ[D.host.F]
        (algebraMap D.host.F D.host.E (tr : D.host.F) * θ - algebraMap D.host.F D.host.E (nm : D.host.F)) := by sorry
