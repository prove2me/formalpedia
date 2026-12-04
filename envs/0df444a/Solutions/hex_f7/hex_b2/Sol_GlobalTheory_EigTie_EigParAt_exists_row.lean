-- Prove2me | solution 1 for GlobalTheory.EigTie.EigParAt.exists_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:41.664426+00:00
-- url     : https://prove2.me/submissions/cfe7bdd9-34d7-4bed-857f-a19e7a1159be

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_EigTie_IsEigSys_congr
import Theorems.hex_37.hex_55.Thm_GlobalTheory_EigTie_EigParAt_evidence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS
import Theorems.hex_33.hex_2c.Thm_GlobalTheory_Triple_heckeVal_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
variable (C : CharFrame D) (Rw : RowSide D) {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  (Y : NExp D.R D.host D.what₂ D.LL0 D.nd X)
variable {C Rw Y} {i : X.Tw} {b : Bool}
namespace GlobalTheory.EigTie
namespace EigParAt
theorem _root_.solution (h : EigParAt C Rw Y i) (hS : SigTiedAt Y i) (s : X.Sig i) (ρ : Reading X i (X.side i s)) :
    ∃ σ π, D.nd.goodRow σ ∧ D.what₂.isot (X.jS i s) σ ≠ ⊥ ∧ IsRowPar Rw σ π ∧
      ∀ k P, k ≤ D.R.r → IsSplitPl D.host P → P ∉ X.S0 i → ∃ x : X.O0 i,
        algebraMap (X.O0 i) (X.O i) x = X.hEig i s k P ∧ ρ.toC x = heckeVal (muBase C (X.l i) (jIdx s)) π k P := by
  have H : ∀ k P, ∃ x : X.O0 i, HkIdx i k P → algebraMap (X.O0 i) (X.O i) x = X.hEig i s k P := fun k P => by
    by_cases hk : HkIdx i k P
    · exact (hS.mem s k P hk).imp fun _ e _ => e
    · exact ⟨0, fun a => (hk a).elim⟩
  choose ev hev using H
  obtain ⟨σ, π, h1, h2, h3, h4⟩ := h.evidence ρ (Finset.mem_Icc.2 (X.jS_range i s)) (ev := ev)
    ((hS.vec s).congr fun k P hk => by rw [hev k P hk, sigEv])
  refine ⟨σ, π, h1, h2, h3, fun k P a c d => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact ⟨1, by rw [map_one, hS.zero], by rw [map_one, GlobalTheory.Triple.heckeVal_zero]⟩
  · exact ⟨ev k P, hev k P ⟨h0, a, c, d⟩, h4 k P ⟨h0, a, c, d⟩⟩
end EigParAt
end GlobalTheory.EigTie
