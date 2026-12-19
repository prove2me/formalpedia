-- Prove2me | Theorems.hex_18.hex_07.Thm_UpperTheory_V_Cj_H_orbConv
-- name    : UpperTheory.V.Cj.H.orbConv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:55:23.361045+00:00
-- url     : https://prove2.me/theorems/18077562-9f7d-526c-8e79-33d9dba9bfb0
-- title:
--   H: orb Conv
-- statement:
--   The H construction uses the orb Conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/LocalLimitConjugates/OrbConv.lean#L21-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/LocalLimitConjugates/OrbConv.lean#L21-L64

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_0f.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_LocInt
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_4c.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_OrbConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
open scoped Pointwise

theorem UpperTheory.V.Cj.H.orbConv :
    UpperTheory.V.Cj.H.OrbConv := by sorry
