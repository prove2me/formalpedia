-- Prove2me | solution 1 for PositivityTheory.ThKU.Vac.symp_dblW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:50.725485+00:00
-- url     : https://prove2.me/submissions/b90b14b1-e575-444a-918c-d5443a000c5b

import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_c6.hex_60.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_hTens_dbl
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
open PositivityTheory PositivityTheory.ThKU PositivityTheory.ThKU.Vac
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
variable {R A α β : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) [Fintype α] [Fintype β]
namespace PositivityTheory.ThKU.Vac
theorem _root_.solution (ξ : A) (JA : Matrix α α A) (JB : Matrix β β A) (x₁ x₂ y₁ y₂ : Matrix α β A) :
    symp c ξ JA (dbl JB) (Matrix.fromCols x₁ x₂) (Matrix.fromCols y₁ y₂) = symp c ξ JA JB x₁ y₁ - symp c ξ JA JB x₂ y₂ := by
  rw [symp, hTens_dbl, mul_sub, map_sub]; rfl
end PositivityTheory.ThKU.Vac
