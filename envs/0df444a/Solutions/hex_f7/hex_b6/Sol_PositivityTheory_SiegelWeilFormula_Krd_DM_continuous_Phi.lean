-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.continuous_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:03:45.299706+00:00
-- url     : https://prove2.me/submissions/724cbdfe-8818-423b-ad9c-36b43591cbe6

import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Definitions.hex_d0.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_UnitaryGroupInverseFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution {ε : ℤˣ} {ζ : ℂ} (hζ : ε = -1 ∧ ζ = 1 ∨ ε = 1 ∧ ζ = Complex.I) :
    Continuous (Phi (n := n) hζ) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · show Continuous fun h : {h : M2 n // InU (Qc n ε)ᵀ h} => phi ζ h.1
    exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  · show Continuous fun h : {h : M2 n // InU (Qc n ε)ᵀ h} => -(JJ n * (phi ζ h.1)ᴴ * JJ n)
    exact ((continuous_const.matrix_mul (((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
      continuous_const).matrix_conjTranspose)).matrix_mul continuous_const).neg
end PositivityTheory.SiegelWeilFormula.Krd.DM
