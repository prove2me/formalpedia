-- Prove2me | solution 2 for GlobalTheory.RowsNonzero.exists_part_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:34.867864+00:00
-- url     : https://prove2.me/submissions/2455f175-115a-462e-b795-47cf16983562

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHeckeOpFullOfLevel
import Theorems.hex_ee.hex_e7.Thm_GlobalTheory_RowsNonzero_realUnif
import Theorems.hex_ac.hex_32.Thm_GlobalTheory_RowsNonzero_heckeOn_mem
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_21.hex_c5.Thm_GlobalTheory_SphericalOps_comm_heckeLin
import Theorems.hex_b4.hex_f9.Thm_GlobalTheory_SphericalOps_labelUnique
import Theorems.hex_3f.hex_4d.Thm_GlobalTheory_exists_common_eigenvector_of_commute
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.RowsNonzero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeckeModel GlobalTheory.SphericalOps
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar} {β : GL (Fin V.rank) (Lev.EAf D)}
namespace GlobalTheory.RowsNonzero
theorem _root_.solution {θ : InfFam D} {M : DSModel V S} {L L' : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
    (h : AtTypePrimes β L) (h' : AtTypePrimes β L') {G : Type} [Group G] [Fintype G] (eG : G ≃* G0 L.Pg L.r) (a : G → ℂ)
    (hpos : 0 < Module.finrank ℂ (goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a))) :
    ∃ c, partFull θ M (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) c ⊓
      goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a) ≠ ⊥ := by
  classical
  have := Module.finite_of_finrank_pos hpos
  have := Module.nontrivial_of_finrank_pos hpos
  have hlev : ∀ T : goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a), ∀ v,
      ∀ k ∈ (levG V β L' : Set (GA D V)), ∀ g, (T : MMap M) v (g * k) = levChi V β L' k * (T : MMap M) v g := fun T =>
    ((GlobalTheory.MultMem.mem_mult_iff D θ V S M _ _ _).1 T.2.1).lev
  obtain ⟨T, hT0, hT⟩ := GlobalTheory.exists_common_eigenvector_of_commute (L := ℂ)
    (ι := {x : HeightOneSpectrum (𝓞 D.host.E) × List ℤ × Finset (GA D V) //
      Hecke₂ V (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) x.1 x.2.1 x.2.2})
    (V := goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a))
    (fun i => (heckeOn M i.1.2.2).restrict fun _ hT => heckeOn_mem h h' eG a i.2 hT)
    (fun i k => LinearMap.ext fun T => Subtype.ext (MultilinearMap.ext fun v =>
      comm_heckeLin (J := levG V β L') (realUnif _) i.2 k.2 (hlev T v)))
  choose x hx using hT
  refine ⟨fun P d => if hR : ∃ R, Hecke₂ V (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) P d R then
    x ⟨(P, d, hR.choose), hR.choose_spec⟩ else 0, fun hb => hT0 (Subtype.ext ?_)⟩
  refine (Submodule.eq_bot_iff _).1 hb _ ⟨(mem_partFull ..).2 ⟨T.2.1, fun P d R hR v => ?_⟩, T.2⟩
  have hex : ∃ R, Hecke₂ V (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) P d R := ⟨R, hR⟩
  rw [dif_pos hex, labelUnique (J := levG V β L') realUnif P d R hex.choose hR hex.choose_spec _ (hlev T v)]
  exact congrArg (fun U : goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a) => (U : MMap M) v)
    (hx ⟨(P, d, hex.choose), hex.choose_spec⟩)
end GlobalTheory.RowsNonzero
