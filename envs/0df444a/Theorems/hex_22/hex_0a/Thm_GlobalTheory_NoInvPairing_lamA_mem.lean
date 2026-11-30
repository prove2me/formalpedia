-- Prove2me | Theorems.hex_22.hex_0a.Thm_GlobalTheory_NoInvPairing_lamA_mem
-- name    : GlobalTheory.NoInvPairing.lamA_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:26.314838+00:00
-- url     : https://prove2.me/theorems/220a9bcd-07bc-54cc-ab28-8e92cdab9611
-- title:
--   No Inv Pairing: lam A mem
-- statement:
--   The No Inv Pairing construction uses the lam A mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L230-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L230-L246

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)

theorem GlobalTheory.NoInvPairing.lamA_mem (al be ga de : List ℚ) (a : Ix (al.length + be.length) (ga.length + de.length)) :
    lamA al be ga de a ∈ al ++ be ++ ga ++ de := by sorry
