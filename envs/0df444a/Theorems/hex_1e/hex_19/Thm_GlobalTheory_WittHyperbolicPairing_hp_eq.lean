-- Prove2me | Theorems.hex_1e.hex_19.Thm_GlobalTheory_WittHyperbolicPairing_hp_eq
-- name    : GlobalTheory.WittHyperbolicPairing.hp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:31.316799+00:00
-- url     : https://prove2.me/theorems/1e19aa02-0a36-5466-9fb0-cf61acbb04d0
-- title:
--   Witt Hyperbolic Pairing: hp eq
-- statement:
--   The Witt Hyperbolic Pairing construction uses the hp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L52-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittHyperbolicPairing
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.WittHyperbolicPairing.hp_eq (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (a b : Matrix (Fin n) (Fin 1) E) :
    hp σ J a b = ∑ j, ∑ i, σ (a i 0) * J i j * b j 0 := by sorry
