-- Prove2me | solution 1 for GlobalTheory.MemN.TypesInhab.exists_nTypes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:59.977364+00:00
-- url     : https://prove2.me/submissions/aee52c46-1b48-4f43-8ece-ceab6950891e

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_MemN_TypesInhab_exists_tie
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_MemN_TypesInhab_goodTupleIdempotent_coeff_mem_subring
import Theorems.hex_82.hex_8e.Thm_GlobalTheory_MemN_TypesInhab_adjoin_le
import Theorems.hex_41.hex_6d.Thm_GlobalTheory_MemN_TypesInhab_exists_goodTuple
import Theorems.hex_e9.hex_f1.Thm_GlobalTheory_MemN_SerInhab_exists_isSer
import Theorems.hex_10.hex_72.Thm_GlobalTheory_Mem_GaloisStage_f_pos
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_Mem_Pre_restRowsFiniteGroupCard_pos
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
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
namespace GlobalTheory.MemN.TypesInhab
theorem _root_.solution : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre)
    (nd : NData B.R B.host W.what₂) (A : NAut nd), IsEmpty nd.Loc → HasChi nd χ →
    (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) →
    (∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p) →
    (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) →
    ∃ T : NTypes A, T.IdempotentMatchesAction ∧ ∀ x, ∃ y : ↥B.LL0, B.embLL (y : B.LL) = T.e0.coeff x := by
  intro B C W χ nd A hE hχ hl hi hg
  choose tg htg using fun (k : Fin 2) (v : nd.PlG k) =>
    GlobalTheory.TameInertiaGen.exists_tameGenAt B.host.E nd.Om (A.plGw k v) (nd.plOm.1 (A.plGw k v)) (nd.plOm.2 _)
  choose e he using fun k : Fin 2 => SerInhab.exists_isSer B.R.r (B.host.g k) B.toPre.restRowsFiniteGroupCard (B.host.g_prime k)
    B.toPre.restRowsFiniteGroupCard_pos ((dvd_pow_self _ (GaloisStage.f_pos B.R).ne').trans
      (Finset.dvd_prod_of_mem (fun k : Fin 2 => (Nat.card (GL (Fin B.R.r) (ZMod (B.host.g k)))) ^ B.R.f)
        (Finset.mem_univ k)))
  obtain ⟨T, hT⟩ : ∃ T : NTypes A, T.eSer = e := ⟨types0 hl hi B.g_cond B.BB_disj tg htg e he, rfl⟩
  subst hT
  obtain ⟨T', h1, h2⟩ := exists_tie T (fun k f hf h0 => ((he k).zero f).1 h0 hf)
    (hg.imp_left (exists_goodTuple T hχ))
  refine ⟨T', h1, fun x => ?_⟩
  obtain ⟨y, hy, hy'⟩ := goodTupleIdempotent_coeff_mem_subring T _ (fun k f x => adjoin_le B _ ((he k).rat f x)) x
  exact ⟨⟨y, hy⟩, by rw [h2]; exact hy'⟩
end GlobalTheory.MemN.TypesInhab
