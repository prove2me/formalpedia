-- Prove2me | Theorems.hex_08.hex_23.Thm_GlobalTheory_CompanionTheory_MM_LatStd_eventually_map_latLoc_eq_latO
-- name    : GlobalTheory.CompanionTheory.MM.LatStd.eventually_map_latLoc_eq_latO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:04:36.711312+00:00
-- url     : https://prove2.me/theorems/0823ad6b-26ee-554a-92b9-c9530b803b90
-- title:
--   Lat Std: eventually map lat Loc eq lat O
-- statement:
--   The Lat Std construction uses the eventually map lat Loc eq lat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMapLatLocEqLatO.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMapLatLocEqLatO.lean#L55-L75

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_f9.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMapLatLocEqLatO
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LatStd
open NumberField IsDedekindDomain Filter
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.MM.LatStd.eventually_map_latLoc_eq_latO {n d : ℕ} {h h' : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)} (hh : h * h' = 1)
    (bs : Module.Basis (Fin d) F E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      (((latLoc F (stdLattice E n) v).toAddSubgroup.map
        (Matrix.mulVecLin (PositivityTheory.SiegelWeilFormula.Gen.matV v h)).toAddMonoidHom : AddSubgroup _) :
          Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v := by sorry
