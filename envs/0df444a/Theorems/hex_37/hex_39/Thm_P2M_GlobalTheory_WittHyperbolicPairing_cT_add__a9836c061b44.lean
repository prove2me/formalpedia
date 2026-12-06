-- Prove2me | Theorems.hex_37.hex_39.Thm_P2M_GlobalTheory_WittHyperbolicPairing_cT_add__a9836c061b44
-- name    : P2M_GlobalTheory_WittHyperbolicPairing_cT_add__a9836c061b44
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:04.775485+00:00
-- url     : https://prove2.me/theorems/373999a8-5cc9-512e-b5eb-17a1ba4dbb57
-- title:
--   P2 M Global Theory Witt Hyperbolic Pairing c T add  a9836c061b44: P2 M Global Theory Witt Hyperbolic Pairing c T add  a9836c061b44
-- statement:
--   The P2 M Global Theory Witt Hyperbolic Pairing c T add  a9836c061b44 construction uses the P2 M Global Theory Witt Hyperbolic Pairing c T add  a9836c061b44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L28-L30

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

theorem P2M_GlobalTheory_WittHyperbolicPairing_cT_add__a9836c061b44 (σ : E →+* E) (a a' : Matrix (Fin n) (Fin 1) E) :
    Formalism.UG.cT σ (a + a') = Formalism.UG.cT σ a + Formalism.UG.cT σ a' := by sorry

alias «GlobalTheory».«WittHyperbolicPairing».«cT_add'» := P2M_GlobalTheory_WittHyperbolicPairing_cT_add__a9836c061b44
