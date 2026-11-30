-- Prove2me | Theorems.hex_41.hex_ae.Thm_Formalism_IndefR_Fin_U1_alg_con
-- name    : Formalism.IndefR.Fin.U1.alg_con
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:15.771347+00:00
-- url     : https://prove2.me/theorems/41aefd93-2c72-5e99-8706-e377c25a1a67
-- title:
--   U1: alg con
-- statement:
--   The U1 construction uses the alg con property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L107-L110

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.alg_con (Δ P R : F) (h : P * P - Δ * (R * R) = 1) :
    algebraMap F (AF F) P * algebraMap F (AF F) P -
      algebraMap F (AF F) Δ * (-algebraMap F (AF F) R * -algebraMap F (AF F) R) = 1 := by sorry
