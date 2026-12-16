-- Prove2me | Theorems.hex_3b.hex_b8.Thm_GlobalTheory_ThK_UnrVacB_tateInt_unit
-- name    : GlobalTheory.ThK.UnrVacB.tateInt_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:09:40.462396+00:00
-- url     : https://prove2.me/theorems/3bb84786-1bc1-5ba5-841a-3f47baeb9d9c
-- title:
--   Unr Vac B: tate Int unit
-- statement:
--   The Unr Vac B construction uses the tate Int unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleImplicitUnfolding.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleImplicitUnfolding.lean#L134-L143

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_86.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalZetaIntegralUnramified
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_7c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleImplicitUnfolding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnrVacB
open GlobalTheory.LocIdeal GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnrVacB.tateInt_unit {ν : Chr F E} {v : Pl F} (hν : ∀ w ∈ aboveF (L := E) F v, UnrAt ν w)
    {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) (s : ℕ) {l u : (AE F E)ˣ} (hl : l ∈ idelesAt E (evFin F v))
    (hu : u ∈ unitsAt E v) : tateInt ν 𝔞 s v (l * u) = tateInt ν 𝔞 s v l := by sorry
