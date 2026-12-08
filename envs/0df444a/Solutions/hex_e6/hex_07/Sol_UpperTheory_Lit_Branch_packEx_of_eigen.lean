-- Prove2me | solution 1 for UpperTheory.Lit.Branch.packEx_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:20.634415+00:00
-- url     : https://prove2.me/submissions/76ca88e8-f765-4910-9f22-d6c1f1e1df6f

import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanSignatureFrames
import Mathlib
import Definitions.hex_d9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalDataStatement
import Definitions.hex_7a.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchDefs
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPack
import Theorems.hex_e8.hex_1c.Thm_UpperTheory_Lit_Branch_locOK_of_eigen
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_45.hex_8d.Thm_GlobalTheory_T_realVectors_allPlaces_of_localData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Branch
open GlobalTheory.PackLoc
namespace UpperTheory.Lit.Branch
theorem _root_.solution : RealInputE → PackEx := by
  intro hRI
  obtain ⟨C, hC, hloc⟩ := locOK_of_eigen hRI
  refine ⟨6 * C, by positivity, ?_⟩
  intro ε CF hCF
  obtain ⟨x₀, hx⟩ := hloc ε CF hCF
  refine ⟨x₀, ?_⟩
  intro D large₂ hε hx0 hS T L μ0 hL G W M hM M₀ MP
  have h := hx D large₂ hε hx0 hS T L μ0 hL G W M hM M₀ MP
  choose εA A εB B v₀ g₀ w c hOK using h
  obtain ⟨p, hp⟩ := GlobalTheory.T.realVectors_allPlaces_of_localData W.θ W.θ_is G.sp.dec0 M₀ MP _ εA A εB B v₀ g₀ w c hOK
  refine ⟨p, ?_⟩
  have e : loss D (6 * C) large₂.sc.b = Fintype.card D.what₂.Tau * (6 * C * ((D.R.r : ℝ) + 1) ^ 4 * Real.log large₂.sc.b) := by
    unfold loss; ring
  rw [e]
  exact hp
end UpperTheory.Lit.Branch
