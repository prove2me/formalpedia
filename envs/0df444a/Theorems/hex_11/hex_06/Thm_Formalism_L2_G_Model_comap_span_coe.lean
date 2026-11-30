-- Prove2me | Theorems.hex_11.hex_06.Thm_Formalism_L2_G_Model_comap_span_coe
-- name    : Formalism.L2.G.Model.comap_span_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:36:56.34979+00:00
-- url     : https://prove2.me/theorems/11068c2f-a63e-4b35-9195-d7a9c50bfc9a
-- title:
--   Model: comap span coe
-- statement:
--   The Model construction uses the comap span coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/ElementaryDivisorBasis.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/ElementaryDivisorBasis.lean#L95-L103

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.comap_span_coe {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] {I : Type} (Vs : Submodule Kf X) (f : I → Vs) :
    (Submodule.span O (Set.range fun i => (f i : X))).comap (Vs.subtype.restrictScalars O) =
      Submodule.span O (Set.range f) := by sorry
