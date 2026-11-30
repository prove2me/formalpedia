-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ng_term_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:26.121665+00:00
-- url     : https://prove2.me/submissions/4fbfaac9-252a-4d19-b3a0-fb49c586c1aa

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_f2.hex_0a.Thm_Formalism_MainNotions_KappaEndpoints_ng_orth_back
import Theorems.hex_59.hex_5a.Thm_Formalism_MainNotions_KappaEndpoints_ng_split
import Theorems.hex_39.hex_e7.Thm_Formalism_MainNotions_KappaEndpoints_ng_MM_L
import Theorems.hex_1a.hex_09.Thm_Formalism_MainNotions_BridgeLemma_gram_det_eq
import Theorems.hex_6f.hex_77.Thm_Formalism_MainNotions_BridgeLemma_isUnitO_mul
import Theorems.hex_b6.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_isUnitO_neg_one_pow
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hP : P.PrimeTo) {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) {v : V}
    (hv : v ∈ t.abelian₂) :
    ∃ m0 ∈ Submodule.span M.L.O (Set.range (Sum.elim t.f t.f')), v - m0 ∈ t.abelian₂ ∧ NgOrth P (v - m0) := by
  have hs := hP.1
  have hu : IsUnitO M (H.gram (Sum.elim t.f t.f')).det := by
    rw [← ng_MM_L hs t, ng_term_gram ht, gram_det_eq P hs]
    exact isUnitO_mul (isUnitO_neg_one_pow _) hP.2.1
  have hmem : ∀ j, Sum.elim t.f t.f' j ∈ t.abelian₂ := by rw [← ng_MM_L hs t]; exact ng_term_MM ht
  obtain ⟨m0, h1, h2, h3⟩ := ng_split t.abelian₂ _ hmem (fun v hv j => ng_term_int ht hv (hmem j)) hu v hv
  refine ⟨m0, h1, h2, ?_⟩
  obtain ⟨_, _, ⟨n, hn, hf, hL⟩, ⟨n', hn', hf', hL'⟩, _⟩ := ht
  constructor
  · refine ng_orth_back P.A (mem_NSet_of_mem_N P.A hn) (fun b => ?_)
    have := h3 (Sum.inl b)
    rwa [Sum.elim_inl, hf] at this
  · refine ng_orth_back P.B (mem_NSet_of_mem_N P.B hn') (fun b => ?_)
    have := h3 (Sum.inr b)
    rwa [Sum.elim_inr, hf'] at this
end Formalism.MainNotions.KappaEndpoints
