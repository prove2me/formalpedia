-- Prove2me | Theorems.hex_18.hex_ff.Thm_UpperTheory_GalC_Alg_qK_act
-- name    : UpperTheory.GalC.Alg.qK_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:53.771689+00:00
-- url     : https://prove2.me/theorems/18fffb49-3a8d-4f57-b061-a952b46a5999
-- title:
--   Alg: q K act
-- statement:
--   The Alg construction uses the q K act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L119-L121

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)

theorem UpperTheory.GalC.Alg.qK_act (f : T) (v : FractionRing O ⊗[O] M) :
    (cutAct T act S (resT T S f)).baseChange (FractionRing O) (qK T act S v) =
      qK T act S ((act f).baseChange (FractionRing O) v) := by sorry
