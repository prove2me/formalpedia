-- Prove2me | solution 1 for GlobalTheory.Mem.GaloisStage.exists_nStage_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:57:11.705767+00:00
-- url     : https://prove2.me/submissions/165ddb69-c2e3-43ef-9b5d-15accfff1900

import Mathlib
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingHomOfIsIntegral
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Theorems.hex_c7.hex_b0.Thm_GlobalTheory_Mem_GaloisStage_exists_places
import Theorems.hex_09.hex_7b.Thm_GlobalTheory_Mem_GaloisStage_unipSer_of_squarefree
import Theorems.hex_7d.hex_a0.Thm_GlobalTheory_Mem_GaloisStage_idempotent_good_tuples_eq_zero
import Theorems.hex_a0.hex_8f.Thm_GlobalTheory_Mem_GaloisStage_good_tuple_condition_of_idempotent_zero
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GaloisStage
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open scoped Pointwise
variable {R : Ranks}
namespace GlobalTheory.Mem.GaloisStage
theorem _root_.solution (B : Base) (C : Cols B) (W : RowsRest B C) (L : LocStage)
    (hsha : ∀ p e, W.shaLen p e = shaTrue B.host p e) (heta : ∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0)
    (hOp : ∀ μ, W.eOp μ = 0) (hMt : ∀ μ j, W.eMt μ j = 0) :
    ∃ N : NStage B C W, N.toLocStage = L := by
  have hsp := fun k => (GlobalTheory.HostSplit.split_of_one_mod B.R B.host _ (B.host.g_prime k) (B.g_cond k)).1
  let nd : NData B.R B.host W.what₂ := nData B.host W.what₂ hsha hsp rfl
  haveI : IsEmpty nd.Loc := inferInstanceAs (IsEmpty Empty)
  choose pl h1 h2 h3 using fun k => exists_places B.host (B.host.g_prime k) (hsp k)
  choose tg htg using fun (k : Fin 2) (v : nd.PlG k) =>
    GlobalTheory.TameInertiaGen.exists_tameGenAt B.host.E nd.Om (pl k v) (nd.plOm.1 (pl k v)) (nd.plOm.2 _)
  let tw := nTw B.LL0 nd
  haveI : IsEmpty tw.Tw := inferInstanceAs (IsEmpty Empty)
  let T := nTypes nd pl h1 h2 h3 B.g_cond B.BB_disj tg htg
  have hT : T.e0 = 0 := idempotent_good_tuples_eq_zero T fun k f hf =>
    @unipSer_of_squarefree _ (@ZMod.instField _ ⟨B.host.g_prime k⟩) _ (two_le_r B.R) _ _ f hf
  exact ⟨{
    toLocStage := L
    nd := nd
    ntw := tw
    naut := nAut nd pl h1 h2 h3
    nbc := nBC _
    nexp := nExp tw
    ntypes := T
    nStage_trivialCharacter_compat := good_tuple_condition_of_idempotent_zero T hT hOp hMt
    nStage_trivialCharacter_coeff_eq := fun g => by
      rw [hT]
      exact map_zero B.embLL
    nth := nTh _
    nbr := fun i => i.elim
    nbr_ind := fun i => i.elim
    self_good := fun i => i.elim
    ntwbr := fun i => i.elim
    ntwbr_ind := fun i => i.elim
    loc_tie := fun i => i.elim
    bc_tie := fun i => i.elim
    rbar_tie := fun i => i.elim
    mtpar_tie := fun i => i.elim
    Z_tie := fun i => i.elim
    Zgood_tie := fun i => i.elim
    etaJ_tie := fun j w a b => (heta j w a b).trans Finset.sum_empty.symm }, rfl⟩
end GlobalTheory.Mem.GaloisStage
