-- Prove2me | Theorems.hex_1d.hex_47.Thm_Formalism_IndefR_Fin_U1_cBq_eq
-- name    : Formalism.IndefR.Fin.U1.cBq_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:15.44714+00:00
-- url     : https://prove2.me/theorems/1d47606c-803a-500c-8d3e-f5f3cf1ada5a
-- title:
--   U1: c Bq eq
-- statement:
--   The U1 construction uses the c Bq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L84-L88

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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

theorem Formalism.IndefR.Fin.U1.cBq_eq {K : Type*} [Field K] (φ : F →+* K) (Δ p r : F) (a b : K) :
    a * -φ ((2 * p * r) / nrm Δ p r) + b * φ ((p * p + Δ * (r * r)) / nrm Δ p r) =
      cBq (φ Δ) a b (φ p) (φ r) := by sorry
