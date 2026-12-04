-- Prove2me | solution 1 for GlobalTheory.BesselChar.inv_fix_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:04:44.511534+00:00
-- url     : https://prove2.me/submissions/3c4259c5-75c1-479d-983f-360d482e6de2

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
theorem _root_.solution {z : Fin n → R} {M M' : Matrix (Fin n) (Fin n) R} (hM : M' * M = 1)
    (h : M *ᵥ z = z) : M' *ᵥ z = z := by
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
end GlobalTheory.BesselChar
