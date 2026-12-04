-- Prove2me | Theorems.hex_0c.hex_1c.Thm_GlobalTheory_UnitaryPlaceSplit_idemAt_mul_self
-- name    : GlobalTheory.UnitaryPlaceSplit.idemAt_mul_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:37:12.558598+00:00
-- url     : https://prove2.me/theorems/0c1c8777-8b1d-553c-bbaf-1a1950327141
-- title:
--   Unitary Place Split: idem At mul self
-- statement:
--   The Unitary Place Split construction uses the idem At mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L24-L27

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.UnitaryPlaceSplit
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.UnitaryPlaceSplit.idemAt_mul_self (v : Pl F) : idemAt v * idemAt v = idemAt v := by sorry
