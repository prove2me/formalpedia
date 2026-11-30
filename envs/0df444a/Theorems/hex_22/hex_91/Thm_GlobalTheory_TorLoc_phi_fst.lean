-- Prove2me | Theorems.hex_22.hex_91.Thm_GlobalTheory_TorLoc_phi_fst
-- name    : GlobalTheory.TorLoc.phi_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:36.449573+00:00
-- url     : https://prove2.me/theorems/229122f9-0b81-51b7-95db-1f50058300bf
-- title:
--   Tor Loc: phi fst
-- statement:
--   The Tor Loc construction uses the phi fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialZeroLocusCoordinates.lean#L407-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialZeroLocusCoordinates.lean#L407-L411

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorLoc
variable (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
variable {D}

theorem GlobalTheory.TorLoc.phi_fst (R : Type) [CommRing R] [Algebra ℚ R]
    (g : HeckeCharacterZeroLocus.locusSubgroup (locusSet D σ β y) (isGroupLocus σ β y) R) :
    (((phi σ β y R g).1 : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D) =
      coordA D R ((g : GL (Fin (Module.finrank ℚ D + 1)) R) : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) := by sorry
