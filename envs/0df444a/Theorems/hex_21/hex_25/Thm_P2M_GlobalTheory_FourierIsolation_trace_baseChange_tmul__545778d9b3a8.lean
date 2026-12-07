-- Prove2me | Theorems.hex_21.hex_25.Thm_P2M_GlobalTheory_FourierIsolation_trace_baseChange_tmul__545778d9b3a8
-- name    : P2M_GlobalTheory_FourierIsolation_trace_baseChange_tmul__545778d9b3a8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:32.666411+00:00
-- url     : https://prove2.me/theorems/2125a986-6241-507e-b67d-282f3a207c69
-- title:
--   P2 M Global Theory Fourier Isolation trace base Change tmul  545778d9b3a8: P2 M Global Theory Fourier Isolation trace base Change tmul  545778d9b3a8
-- statement:
--   The P2 M Global Theory Fourier Isolation trace base Change tmul  545778d9b3a8 construction uses the P2 M Global Theory Fourier Isolation trace base Change tmul  545778d9b3a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L207-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L207-L213

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
omit [NumberField F]

theorem P2M_GlobalTheory_FourierIsolation_trace_baseChange_tmul__545778d9b3a8 {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] (R : Type) [CommRing R]
    [Algebra F R] (a : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (a ⊗ₜ[F] e) = a * algebraMap F R (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«FourierIsolation».«trace_baseChange_tmul'» := P2M_GlobalTheory_FourierIsolation_trace_baseChange_tmul__545778d9b3a8
