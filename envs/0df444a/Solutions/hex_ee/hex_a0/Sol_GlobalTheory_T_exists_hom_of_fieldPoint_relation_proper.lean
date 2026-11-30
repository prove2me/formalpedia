-- Prove2me | solution 1 for GlobalTheory.T.exists_hom_of_fieldPoint_relation_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:21.249808+00:00
-- url     : https://prove2.me/submissions/d9ef8e8e-7859-438f-9822-eecd034dd707

import Mathlib
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfFieldPointRelationProper
import Mathlib
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfIsProperOfExistsUniqueFieldPointOfIsInteg
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfFieldPointRelationProperStatement
import Theorems.hex_19.hex_bc.Thm_GlobalTheory_FieldPointGraph_exists_hom_of_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q P S : Scheme.{0}) (q : Q ⟶ S) (p : P ⟶ S) [IsProper p] [IsNoetherian Q] [GlobalTheory.IsNormalScheme Q] (R : ∀ (K : Type) [Field K], (Sp K ⟶ Q) → (Sp K ⟶ P) → Prop), (∀ (K : Type) [Field K] (z : Sp K ⟶ Q) (w : Sp K ⟶ P), R K z w → z ≫ q = w ≫ p) → (∀ (K : Type) [Field K] (z : Sp K ⟶ Q), ∃! w, R K z w) → (∀ (K K' : Type) [Field K] [Field K'] (ι : K →+* K') (z : Sp K ⟶ Q) (w : Sp K ⟶ P), R K z w → R K' (spMap ι ≫ z) (spMap ι ≫ w)) → (∀ (A : Type) [CommRing A] [IsDomain A] [ValuationRing A] (u : Sp A ⟶ Q) (v : Sp A ⟶ P), u ≫ q = v ≫ p → R (FractionRing A) (spMap (algebraMap A (FractionRing A)) ≫ u) (spMap (algebraMap A (FractionRing A)) ≫ v) → R (IsLocalRing.ResidueField A) (spMap (IsLocalRing.residue A) ≫ u) (spMap (IsLocalRing.residue A) ≫ v)) → ∃ h : Q ⟶ P, h ≫ p = q ∧ ∀ (K : Type) [Field K] (z : Sp K ⟶ Q), R K z (z ≫ h) := by
  first | exact @GlobalTheory.FieldPointGraph.exists_hom_of_rel | exact GlobalTheory.FieldPointGraph.exists_hom_of_rel | (intros; apply GlobalTheory.FieldPointGraph.exists_hom_of_rel <;> assumption)
end _root_.GlobalTheory.T
