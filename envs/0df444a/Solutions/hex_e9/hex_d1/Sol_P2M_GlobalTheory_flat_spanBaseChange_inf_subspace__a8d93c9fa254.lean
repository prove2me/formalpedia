-- Prove2me | solution 1 for P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:50:05.558699+00:00
-- url     : https://prove2.me/submissions/92b63ecc-8126-400a-a819-2c806bfb0252

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange
import Theorems.hex_c9.hex_13.Thm_GlobalTheory_spanBaseChange_inf_subspace
import Theorems.hex_cd.hex_d2.Thm_GlobalTheory_finrank_spanBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
namespace flat_spanBaseChange_inf_subspace
theorem _root_.solution.{u, v} {R : Type*} (K S : Type*) (L : Type u)
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K] [Field L]
    [Algebra R S] [FaithfulSMul R S] [Module.Flat R S]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    {V : Type v} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (M : Submodule R V) (W : Submodule K V) :
    spanBaseChange K S L (M ⊓ W.restrictScalars R) =
        spanBaseChange K S L M ⊓ (W.baseChange L).restrictScalars S ∧
      Cardinal.lift.{v} (Module.rank S (spanBaseChange K S L M)) =
        Cardinal.lift.{max u v} (Module.rank R M) ∧
      Cardinal.lift.{v} (Module.rank L (W.baseChange L)) =
        Cardinal.lift.{max u v} (Module.rank K W) ∧
      Module.finrank S (spanBaseChange K S L M) = Module.finrank R M ∧
      Module.finrank L (W.baseChange L) = Module.finrank K W :=
  ⟨spanBaseChange_inf_subspace K S L M W, lift_rank_spanBaseChange K S L M,
    lift_rank_baseChange L W, finrank_spanBaseChange K S L M, finrank_baseChange L W⟩
end flat_spanBaseChange_inf_subspace
end GlobalTheory
