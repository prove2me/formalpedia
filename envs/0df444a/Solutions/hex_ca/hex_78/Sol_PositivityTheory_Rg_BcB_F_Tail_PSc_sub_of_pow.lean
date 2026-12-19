-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.PSc.sub_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:35:03.503463+00:00
-- url     : https://prove2.me/submissions/8ee5ef81-de85-4e6e-ac62-5e76d1a8ba6c

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_4a.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocFinal
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_2a.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PScFin
import Theorems.hex_ee.hex_35.Thm_PositivityTheory_Rg_BcB_F_Tail_PSc_nonnil_of_pow
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_6c.hex_dc.Thm_GlobalTheory_CompanionTheory_ProdLen_prodFinLen
import Theorems.hex_3e.hex_ea.Thm_GlobalTheory_CompanionTheory_SmGLBridge_irreducibleAdmissible
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_74.hex_99.Thm_GlobalTheory_LeviFactor_finiteDimensional_fixed_of_hasFiniteLength
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_87.hex_6e.Thm_P2M_PositivityTheory_Rg_BcN_F2_Final_subOfNonNil__763da086b0b1
import Theorems.hex_c4.hex_d6.Thm_PositivityTheory_Rg_BcN_F2_Final_prodFinLen
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PSc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Tail.PSc
theorem _root_.solution {n : ℕ} (D : Pre E n) (w : Pl E) (K' : Subgroup (GLw n w)) (e : GLw n w → ℂ) (he : IsHk K' e)
    (P : SmIrr (GLw n w))
    (hkill : ∀ τ : SmIrr (GLw n w), GlobalTheory.SmGL.IsSubquotient τ.ρ (prodAt D w) → IsEmpty (τ.ρ.Equiv P.ρ) →
      ∀ v ∈ fixed τ.ρ K', hk τ.ρ K' e v = 0)
    (m : ℕ) (hdim : Module.finrank ℂ (fixed (prodAt D w) K') < m) (u : _) (hu : u ∈ fixed (prodAt D w) K')
    (hne : (hk (prodAt D w) K' e)^[m - 1] u ≠ 0) : GlobalTheory.SmGL.IsSubquotient P.ρ (prodAt D w) := by
  have hsm : GlobalTheory.PRep.IsSmooth (prodAt D w) := GlobalTheory.SmGL.isSmooth_parInd _ _
  have hfl : GlobalTheory.SmGL.HasFiniteLength (prodAt D w) :=
    PositivityTheory.Rg.BcN.F2.Final.prodFinLen (w.adicCompletion E) (Fin n) (Fin D.c) (fun i => Fin (D.N i))
      (GlobalTheory.SmGL.stdBlocks D.N D.h) (fun i => (D.σ i w).V) (fun i => (D.σ i w).ρ) (fun i => (D.σ i w).smooth)
      (fun i => (D.σ i w).irred)
  haveI : FiniteDimensional ℂ (fixed (prodAt D w) K') :=
    GlobalTheory.LeviFactor.finiteDimensional_fixed_of_hasFiniteLength
      (fun Y _ _ π hs hi => GlobalTheory.CompanionTheory.SmGLBridge.irreducibleAdmissible (w.adicCompletion E) (Fin n) Y π hs hi)
      hsm hfl K' he.1 he.2.1
  refine PositivityTheory.Rg.BcN.F2.Final.subOfNonNil' (w.adicCompletion E) (Fin n) K' e he P.V P.ρ P.smooth P.irred _
    (prodAt D w) hsm hfl ?_ ?_
  · intro W _ _ τ hs hi hsub hemp v hv
    exact hkill ⟨W, τ, hs, hi⟩ hsub hemp v hv
  · exact nonnil_of_pow (prodAt D w) K' e he (m - 1) (by omega) u hu hne
end PositivityTheory.Rg.BcB.F.Tail.PSc
