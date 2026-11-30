-- Prove2me | Theorems.hex_38.hex_19.Thm_P2M_Formalism_WachCohomologyFacts_PExt_ext__N_27b67704c869
-- name    : P2M_Formalism_WachCohomologyFacts_PExt_ext__N_27b67704c869
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:16.70409+00:00
-- url     : https://prove2.me/theorems/3819340e-0035-51c8-809f-39abf348371d
-- title:
--   P2 M Formalism Wach Cohomology Facts PExt ext  N 27b67704c869: P2 M Formalism Wach Cohomology Facts PExt ext  N 27b67704c869
-- statement:
--   The P2 M Formalism Wach Cohomology Facts PExt ext  N 27b67704c869 construction uses the P2 M Formalism Wach Cohomology Facts PExt ext  N 27b67704c869 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L95-L106

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
variable {W}

theorem P2M_Formalism_WachCohomologyFacts_PExt_ext__N_27b67704c869 {y : ZMod n → V} {k0 : ℕ} (hk0 : ∀ j, B.q ^ k0 • y j ∈ W.N j) (i : ZMod n) :
    ∀ p ∈ NN W i, ∃ k : ℕ, B.q ^ k • extMap (W.φ i) E.φ (y (i + 1)) p ∈ NN W (i + 1) := by sorry

alias «Formalism».«WachCohomologyFacts».«PExt».«ext_φN» := P2M_Formalism_WachCohomologyFacts_PExt_ext__N_27b67704c869
