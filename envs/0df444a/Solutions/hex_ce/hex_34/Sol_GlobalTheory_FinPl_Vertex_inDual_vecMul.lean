-- Prove2me | solution 1 for GlobalTheory.FinPl.Vertex.inDual_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:49:14.250666+00:00
-- url     : https://prove2.me/submissions/7c8bf02f-5608-4807-86fe-db5ee32fc89b

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_5d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearModelLatticeVacuumBaseStatement
import Definitions.hex_a5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SourceLiftAtGluedPlaceProofStatement
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalFieldStatement
import Definitions.hex_73.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLineComponentsContractionStatement
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactMapsPair
import Definitions.hex_36.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhatStatement
import Definitions.hex_b3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhatStatement
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_74.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingDualIndicatorAddNonzeroCosetsStatement
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosetsStatement
import Definitions.hex_ab.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleUnfoldingStepAtGluedFinitePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_Idele_mem_smul_iff
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd InDual mainDatum)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Vertex
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.Vertex
theorem _root_.solution {L : Submodule 𝒪[k] (n → k)} {g : GL n k} (hg : g • L = L) (η : n → k) :
    InDual L (η ᵥ* g.val) ↔ InDual L η := by
  have h1 : ∀ y, y ∈ L → g • y ∈ L := fun y hy => by
    rw [← hg]; exact Submodule.smul_mem_pointwise_smul y g L hy
  have h2 : ∀ y, y ∈ L → g⁻¹ • y ∈ L := fun y hy => GlobalTheory.LatPair.mem_smul_iff.1 (by rw [hg]; exact hy)
  constructor
  · intro h y hy
    have := h _ (h2 y hy)
    rwa [← dotProduct_mulVec, show g.val *ᵥ (g⁻¹ • y) = y from smul_inv_smul g y] at this
  · intro h y hy
    rw [← dotProduct_mulVec]
    exact h _ (h1 y hy)
end GlobalTheory.FinPl.Vertex
