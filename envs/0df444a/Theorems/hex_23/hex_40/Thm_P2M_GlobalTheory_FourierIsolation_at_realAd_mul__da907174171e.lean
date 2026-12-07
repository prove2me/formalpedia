-- Prove2me | Theorems.hex_23.hex_40.Thm_P2M_GlobalTheory_FourierIsolation_at_realAd_mul__da907174171e
-- name    : P2M_GlobalTheory_FourierIsolation_at_realAd_mul__da907174171e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:35.628104+00:00
-- url     : https://prove2.me/theorems/2340d0a3-d572-558f-9f7c-0e4bcc9c5a32
-- title:
--   P2 M Global Theory Fourier Isolation at real Ad mul  da907174171e: P2 M Global Theory Fourier Isolation at real Ad mul  da907174171e
-- statement:
--   The P2 M Global Theory Fourier Isolation at real Ad mul  da907174171e construction uses the P2 M Global Theory Fourier Isolation at real Ad mul  da907174171e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L193-L201

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_FourierIsolation_at_realAd_mul__da907174171e (t : ℝ) (c : AF F) : At (evI F) (realAd F t * c) := by sorry

alias «GlobalTheory».«FourierIsolation».«at_realAd_mul'» := P2M_GlobalTheory_FourierIsolation_at_realAd_mul__da907174171e
