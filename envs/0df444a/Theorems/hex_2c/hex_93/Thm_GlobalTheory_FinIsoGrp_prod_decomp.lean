-- Prove2me | Theorems.hex_2c.hex_93.Thm_GlobalTheory_FinIsoGrp_prod_decomp
-- name    : GlobalTheory.FinIsoGrp.prod_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:43.616702+00:00
-- url     : https://prove2.me/theorems/2c9387c9-99c1-55af-a20f-49d0fd275004
-- title:
--   Fin Iso Grp: prod decomp
-- statement:
--   The Fin Iso Grp construction uses the prod decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L191-L201

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinIsoGrp
open Formalism.UG
open scoped TensorProduct
variable {F E A B : Type} [Field F] [CommRing E] [Algebra F E] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

theorem GlobalTheory.FinIsoGrp.prod_decomp (x : (A × B) ⊗[F] E) :
    TensorProduct.map (LinearMap.inl F A B) LinearMap.id
        (Algebra.TensorProduct.map (AlgHom.fst F A B) (AlgHom.id F E) x) +
      TensorProduct.map (LinearMap.inr F A B) LinearMap.id
        (Algebra.TensorProduct.map (AlgHom.snd F A B) (AlgHom.id F E) x) = x := by sorry
