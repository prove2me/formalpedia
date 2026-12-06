-- Prove2me | solution 1 for GlobalTheory.FunObj.GridChoice.sumOK_flat_fin_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:10:18.508563+00:00
-- url     : https://prove2.me/submissions/38412ea8-8ece-426f-83d1-c8c6d6381af0

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_FunObj_isTensor_Tflip
import Theorems.hex_cf.hex_9f.Thm_GlobalTheory_FunObj_GridChoice_exists_isCosExpansion
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_AbLaw_FromCube_square
import Theorems.hex_f4.hex_a4.Thm_GlobalTheory_Frames_ChgBC_square
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_FunObj_FiniteSupport_finite_unfSupport
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_be.hex_cf.Thm_GlobalTheory_FunObj_Good_locGrid_isGood
import Theorems.hex_9b.hex_69.Thm_GlobalTheory_FunObj_flatIntegrable
import Theorems.hex_2d.hex_da.Thm_GlobalTheory_FunObj_isUnif_unifAt
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_FunObj_isUnitVol_unitVol
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
namespace GlobalTheory.FunObj
namespace GridChoice
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) (Φ : G.Datum)
    (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) :
    (∀ w ∈ locPl G t, FlatIntegrable (G := locGrid G t w) one_le_sLen (psiAt W w) (unitVol w) (Tflip W S.B t Φ w)) ∧
      (S.supp t Φ).Finite ∧ ∀ β, ∃ τ, S.IsCosExpansion t Φ β τ := by
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have hcond : ∀ w ∈ locPl G t, HasConductor (psiAt W w) 1 := fun w hw =>
    (((Good.locGrid_isGood hL G W t hde hc).1 w hw).square 0 hm 0 hm).cond
  refine ⟨fun w hw => ?_, ?_, fun β => S.exists_isCosExpansion hL t Φ hde hc β⟩
  · haveI := (isUnitVol_unitVol w).1
    exact flatIntegrable one_le_sLen (psiAt W w) (unitVol w) (isUnif_unifAt w) (hcond w hw).continuous
      (isTensor_Tflip hL W S.B t Φ hde hc hw)
  · refine Set.Finite.subset (Set.Finite.pi' (κ := fun w : locPl G t => Cosets (G := locGrid G t w.1) one_le_sLen
      (givenLevel G t w.1)) (t := fun w : locPl G t => unfSupport (psiAt W w.1) (unitVol w.1) (keepAt G w.1)
      (repsAt G t w.1) (Tflip W S.B t Φ w.1)) fun w => ?_) fun β hβ => hβ
    haveI := (isUnitVol_unitVol w.1).1
    have hT := isTensor_Tflip hL W S.B t Φ hde hc w.2
    have hE : Even (locGrid G t w.1).m := D.R.m_even
    have hJ : ∀ j, 0 < j → j < (locGrid G t w.1).m →
        IsOpen (givenLevel G t w.1 ((locGrid G t w.1).m, j) : Set (GL (Fin ((locGrid G t w.1).rank
          ((locGrid G t w.1).m, j))) (Kw w.1))) := fun j _ _ => (GivenAdm.givenLevel_open hL w.2 _).1
    exact FiniteSupport.finite_unfSupport (locGrid G t w.1) one_le_sLen (psiAt W w.1) (unitVol w.1) (unifAt w.1)
      (depthAt G w.1) (Tflip W S.B t Φ w.1) (givenLevel G t w.1) hE (isUnif_unifAt w.1) (hcond w.1 w.2) hT hJ
      (keepAt G w.1) (repsAt G t w.1)
end GridChoice
end GlobalTheory.FunObj
