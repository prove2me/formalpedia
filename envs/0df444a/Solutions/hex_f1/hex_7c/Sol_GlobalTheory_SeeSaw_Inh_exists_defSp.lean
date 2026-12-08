-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Inh.exists_defSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:03:06.075615+00:00
-- url     : https://prove2.me/submissions/8503ed52-e145-4117-b0df-c091e32dcf6d

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_PolarizationScalarImPos
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Definitions.hex_c0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsCart
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Theorems.hex_f5.hex_7f.Thm_GlobalTheory_SeeSaw_Inh_exists_cartan_pm
import Theorems.hex_0d.hex_f6.Thm_GlobalTheory_SeeSaw_Inh_coCpt_of_isDefinite
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct ComplexOrder MatrixOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Inh
variable {D : D7}
namespace GlobalTheory.SeeSaw.Inh
theorem _root_.solution {V : HSp D} (hs : V.SigOK) (hd : V.IsDefinite) : ∃ x : DefSp V, x.Is := by
  have h : ∀ τ, ∃ s B, IsCartanInv (gramAt D V τ) s ∧ (s = 1 ∨ s = -1) ∧ ∃ p, IsONBasis (gramAt D V τ) s B p := fun τ => by
    refine exists_cartan_pm _ ?_
    have h1 := hs (tauE D τ)
    rcases hd (tauE D τ) with h2 | h2 <;> rw [h2] at h1
    · exact Or.inl h1
    · exact Or.inr h1
  choose s B h1 h2 h3 using h
  exact ⟨⟨s, B, _, (GlobalTheory.Unf.Inhab.nonempty_vol V).some⟩, hs, coCpt_of_isDefinite hs hd, h1, h2, h3,
    GlobalTheory.PlaceModel.isSelfDualC_latFrame V⟩
end GlobalTheory.SeeSaw.Inh
