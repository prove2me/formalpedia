-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.prF_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:39.587954+00:00
-- url     : https://prove2.me/submissions/f359d7e4-dbe6-4fb0-a115-b63955125ab6

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_d7.hex_95.Thm_GlobalTheory_CompanionTheory_FlagHerm_Cm_mem
import Theorems.hex_44.hex_cb.Thm_GlobalTheory_CompanionTheory_FlagHerm_cd_mul
import Theorems.hex_70.hex_74.Thm_GlobalTheory_CompanionTheory_FlagHerm_cd_ct
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution {Q : Mat n} (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) : ContDiffOn ℝ ∞ (prF Q) (GLs n) := by
  have hi : ContDiffOn ℝ ∞ (fun x : Mat n => x⁻¹) (GLs n) := GlobalTheory.CompanionTheory.LengthGL.contDiffOn_inv
  have hB : ContDiffOn ℝ ∞ (fun x : Mat n => x⁻¹ * Q) (GLs n) := cd_mul hi contDiffOn_const
  have hC : ContDiffOn ℝ ∞ (Cm Q) (GLs n) := (cd_mul (cd_ct hB) hB).add contDiffOn_const
  have hD : ContDiffOn ℝ ∞ (fun x => (Cm Q x)⁻¹) (GLs n) := hi.comp hC fun x hx => Cm_mem hQ hQ2 hx
  exact cd_mul (cd_mul hB hD) (cd_ct hB)
end GlobalTheory.CompanionTheory.FlagHerm
