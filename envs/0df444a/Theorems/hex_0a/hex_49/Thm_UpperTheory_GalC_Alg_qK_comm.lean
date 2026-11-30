-- Prove2me | Theorems.hex_0a.hex_49.Thm_UpperTheory_GalC_Alg_qK_comm
-- name    : UpperTheory.GalC.Alg.qK_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:16.602371+00:00
-- url     : https://prove2.me/theorems/0a49df20-9831-430c-8c92-da67995fe5f1
-- title:
--   Alg: q K comm
-- statement:
--   The Alg construction uses the q K comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L111-L117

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

theorem UpperTheory.GalC.Alg.qK_comm {β : Module.End O M} {γ : Module.End O (cutM T act S)}
    (h : ∀ m, γ ((outM T act S).mkQ m) = (outM T act S).mkQ (β m)) (v : FractionRing O ⊗[O] M) :
    γ.baseChange (FractionRing O) (qK T act S v) = qK T act S (β.baseChange (FractionRing O) v) := by sorry
