-- Prove2me | Theorems.hex_3b.hex_5c.Thm_GlobalTheory_UnrEuler_idealVal_diffE
-- name    : GlobalTheory.UnrEuler.idealVal_diffE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:59:41.003692+00:00
-- url     : https://prove2.me/theorems/3b5c53b6-557a-526f-8321-0113122b7c2f
-- title:
--   Unr Euler: ideal Val diff E
-- statement:
--   The Unr Euler construction uses the ideal Val diff E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineOneParameterHomomorphism.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineOneParameterHomomorphism.lean#L118-L129

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrEuler.idealVal_diffE : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ ν : Chr F E, (∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1) → (∀ w : HeightOneSpectrum (𝓞 E), FractionalIdeal.count E w (diffE E) ≠ 0 → UnrAt ν w) → idealVal ν (diffE E) = 1 := by sorry
