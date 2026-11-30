-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.tendsto_DD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:18.897793+00:00
-- url     : https://prove2.me/submissions/3efd060d-f1de-4901-a709-4111000ad2bc

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_Amp_StabHaar_DD_unit
import Theorems.hex_2c.hex_b1.Thm_GlobalTheory_Amp_StabHaar_ep_ne
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_Amp_StabHaar_tendsto_DD
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {n : Mat k r} (hn : n ∈ Nset k r) :
    Tendsto (fun m => (DD k r (ep m) * n * (DD k r (ep m))⁻¹)⁻¹) atTop (𝓝 1) := by
  have hinv : n⁻¹ ∈ Nset k r := (Formalism.QuantumDeterminants.nSubgroup k r).2.2 n hn
  have he : ∀ m : ℕ, (DD k r (ep m) * n * (DD k r (ep m))⁻¹)⁻¹ = DD k r (ep m) * n⁻¹ * (DD k r (ep m))⁻¹ := by
    intro m
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (DD_unit (ep_ne m)), Matrix.mul_assoc]
  exact (tendsto_congr he).2 (tendsto_DD hinv)
end GlobalTheory.Amp.StabHaar
