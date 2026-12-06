-- Prove2me | Theorems.hex_2c.hex_0a.Thm_GlobalTheory_MixedLagrXDbl_dblRat_injective
-- name    : GlobalTheory.MixedLagrXDbl.dblRat_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:20.647888+00:00
-- url     : https://prove2.me/theorems/2c0aa6bd-1d7a-5b39-9cf5-6c8963abb003
-- title:
--   Mixed Lagr XDbl: dbl Rat injective
-- statement:
--   The Mixed Lagr XDbl construction uses the dbl Rat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairTransferAlongPlane.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairTransferAlongPlane.lean#L25-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_05.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlane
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
open GlobalTheory GlobalTheory.MixedLagrXDbl
open GlobalTheory.MixedLagrX

theorem GlobalTheory.MixedLagrXDbl.dblRat_injective (F : Type) [Field F] (κ : Type) : Function.Injective (dblRat F κ) := by sorry
