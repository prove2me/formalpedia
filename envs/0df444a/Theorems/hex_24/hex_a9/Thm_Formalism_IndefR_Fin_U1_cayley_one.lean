-- Prove2me | Theorems.hex_24.hex_a9.Thm_Formalism_IndefR_Fin_U1_cayley_one
-- name    : Formalism.IndefR.Fin.U1.cayley_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:54:00.619942+00:00
-- url     : https://prove2.me/theorems/24a91814-cb6b-5eb2-a799-477810ffb5c1
-- title:
--   U1: cayley one
-- statement:
--   The U1 construction uses the cayley one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L69-L76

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

theorem Formalism.IndefR.Fin.U1.cayley_one {K : Type*} [Field K] (Δ p r : K) (h : nrm Δ p r ≠ 0) :
    (p * p + Δ * (r * r)) / nrm Δ p r * ((p * p + Δ * (r * r)) / nrm Δ p r) -
      Δ * ((2 * p * r) / nrm Δ p r * ((2 * p * r) / nrm Δ p r)) = 1 := by sorry
