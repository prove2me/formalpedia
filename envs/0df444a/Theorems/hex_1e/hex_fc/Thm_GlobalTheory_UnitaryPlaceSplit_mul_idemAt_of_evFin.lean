-- Prove2me | Theorems.hex_1e.hex_fc.Thm_GlobalTheory_UnitaryPlaceSplit_mul_idemAt_of_evFin
-- name    : GlobalTheory.UnitaryPlaceSplit.mul_idemAt_of_evFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:36:18.99311+00:00
-- url     : https://prove2.me/theorems/1efc587d-692c-5120-81dd-d8a1840a34f0
-- title:
--   Unitary Place Split: mul idem At of ev Fin
-- statement:
--   The Unitary Place Split construction uses the mul idem At of ev Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L29-L38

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

theorem GlobalTheory.UnitaryPlaceSplit.mul_idemAt_of_evFin (v : Pl F) {u : AF F} (hu : evFin F v u = 0) : u * idemAt v = 0 := by sorry
