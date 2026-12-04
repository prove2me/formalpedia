-- Prove2me | solution 1 for GlobalTheory.FunObj.IsSquareConst.of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:49:00.464901+00:00
-- url     : https://prove2.me/submissions/c6684157-1230-4422-ae90-b0edd2616340

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Theorems.hex_f0.hex_87.Thm_GlobalTheory_FunObj_translates_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m)
variable {W B ρ t i j}
namespace GlobalTheory.FunObj
namespace IsSquareConst
theorem _root_.solution {c : ℂ} (hc : IsSquareConst W B ρ t i j c) {M : Vol G} (hM : M.Is t) {Θ Θ'}
    (hΘ : IsMatched B t ρ i j Θ Θ') {g g₁} (h : IntegrableOn (kerBig W Θ g g₁) (M.fd _) (M.ν _))
    (h' : IntegrableOn (kerSmall W Θ' g g₁) (M.fd _) (M.ν _)) :
    ∫ u in M.fd _, kerBig W Θ g g₁ u ∂M.ν _ = c * ∫ u in M.fd _, kerSmall W Θ' g g₁ u ∂M.ν _ := by
  have := hc M hM Θ Θ' hΘ (Finsupp.single 1 1) g g₁ ⟨h, by rwa [(translates_one _).1]⟩
  rwa [(translates_one _).1, (translates_one (fun _ => 0)).2, one_mul] at this
end IsSquareConst
end GlobalTheory.FunObj
