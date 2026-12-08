-- Prove2me | solution 1 for GlobalTheory.Asc.FamilyModel.gen_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:34.087195+00:00
-- url     : https://prove2.me/submissions/524b0c90-5ffb-452b-af15-e16426d6c1db

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_02.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGra
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_GenInhabited
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_Asc_FamilyModel_exists_gen
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_InertTrivial_exists_gen
import Theorems.hex_14.hex_c3.Thm_GlobalTheory_Unf_Inhab_exists_chain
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.FamilyModel
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ConjWeil
variable {D : D7}
namespace GlobalTheory.Asc.FamilyModel
theorem _root_.solution (D : D7) : ∃ (ψ : AddChar (AF D.host.F) ℂ) (V V₀ W : HSp D) (a : Gen ψ V V₀ W 1 (Fin 2)),
    a.Is ∧ V₀.rank = 2 ∧ W.rank = 3 ∧ a.m = Measure.count ∧ ∀ y, ∀ x ∈ flagN a.d, ‖a.Th y x‖ = 1 := by
  obtain ⟨⟨ψ, hψ⟩, -⟩ := Inhab.exists_chain D
  obtain ⟨a, h1, -, h2, -, h3⟩ := exists_gen hψ (Inhab.besPlane (GlobalTheory.RegSW.Model.hypFour D) one_ne_zero) (hypDecThree D) 2 fun _ => 1
  exact ⟨ψ, _, _, _, a, h1, rfl, rfl, h2, h3⟩
end GlobalTheory.Asc.FamilyModel
