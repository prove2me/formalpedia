-- Prove2me | solution 1 for GlobalTheory.Mem.Df.Model.exists_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:16.066059+00:00
-- url     : https://prove2.me/submissions/8337b0d7-2468-4d30-a903-6a5f12e1d647

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Theorems.hex_bb.hex_75.Thm_GlobalTheory_Mem_Df_Model_nonempty_rowsDef
import Theorems.hex_d3.hex_a3.Thm_GlobalTheory_Mem_Df_Model_exists_ambTrue
import Theorems.hex_25.hex_cb.Thm_GlobalTheory_Mem_Df_Model_exists_later
import Theorems.hex_4f.hex_fb.Thm_GlobalTheory_Mem_Df_Model_nontrivial_reference_forms
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_fe.hex_4b.Thm_GlobalTheory_Mem_Col2_TrueColsTest_exists_ok_pins
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
namespace GlobalTheory.Mem.Df.Model
theorem _root_.solution : ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (hX : B.fields.Ok) (Z : TC.Later B (I.cols l))
    (e : ∀ a : (I.cols l).Tup, MtCx I a ≃ₗ[ℂ] Z.W.Amb a) (A : AmbForm (I.rec7 l Z) (RowSide.sharp (I.rec7 l Z))),
    I.Ok ∧ TC.Pins B X ∧ I.muStar ≠ I.mu0 ∧ DefTrue I l hX Z.W e ∧ StandIn Z.W ∧ AmbTrue I l hX Z e A ∧
      Nontrivial (Z.W.Amb (I.cols l).mu0) := by
  obtain ⟨B, X, I, hL, h, hP, hs⟩ := TrueColsTest.exists_ok_pins
  have hX := (base_fields_primes_ok B X).1
  have l := TrueColsTest.laws h
  obtain ⟨Rw⟩ := nonempty_rowsDef I l hX h
  obtain ⟨⟨W, V, S, N, G⟩, hZ⟩ := exists_later I l hX hL Rw
  obtain rfl : W = Rw.W := hZ
  obtain ⟨A, hA⟩ := exists_ambTrue I l hX ⟨Rw.W, V, S, N, G⟩ Rw.e Rw.tru
  have : Nontrivial (MtCx I (I.cols l).mu0) := nontrivial_reference_forms I hX h
  exact ⟨B, X, I, l, hX, ⟨Rw.W, V, S, N, G⟩, Rw.e, A, h, hP, hs, Rw.tru, Rw.std, hA, (Rw.e (I.cols l).mu0).symm.toEquiv.nontrivial⟩
end GlobalTheory.Mem.Df.Model
