-- Prove2me | solution 1 for GlobalTheory.RowsNonzero.isHeckeOpFull_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:19.194412+00:00
-- url     : https://prove2.me/submissions/42403040-3fce-4c75-bc9c-c0175fef1480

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
import Theorems.hex_11.hex_1f.Thm_GlobalTheory_RowsNonzero_AtTypePrimes_split
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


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
theorem _root_.solution {L L' : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (h' : AtTypePrimes β L')
    {P : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {A : Finset (GA D V)}
    (hA : Hecke₂ V (levS V β L) (levChi V β L) (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) P d A) :
    Hecke₂ V (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) P d A := by
  obtain ⟨e, f, ϖ, α, hS, hp, h1, h2, hd, hJ, -, hα, hD, hR, hc⟩ := hA
  obtain ⟨k1, k2, -⟩ := h'.split hS hp
  refine ⟨e, f, ϖ, α, hS, hp, h1, h2, hd, k1, k2, hα, hD, hR, ?_⟩
  have : {k | k ∈ levS V β L' ∧ SuppF V f k} = {k | k ∈ levS V β L ∧ SuppF V f k} :=
    Set.ext fun k => and_congr_left fun hk => (k1 k hk).trans (hJ k hk).symm
  rwa [this]
end GlobalTheory.RowsNonzero
