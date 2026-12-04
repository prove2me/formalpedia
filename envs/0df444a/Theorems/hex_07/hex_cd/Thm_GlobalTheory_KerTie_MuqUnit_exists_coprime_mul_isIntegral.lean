-- Prove2me | Theorems.hex_07.hex_cd.Thm_GlobalTheory_KerTie_MuqUnit_exists_coprime_mul_isIntegral
-- name    : GlobalTheory.KerTie.MuqUnit.exists_coprime_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:56:19.791844+00:00
-- url     : https://prove2.me/theorems/07cd4226-410a-5820-a823-7aa5a1274be1
-- title:
--   Muq Unit: exists coprime mul is Integral
-- statement:
--   The Muq Unit construction uses the exists coprime mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCoprimeMulIsIntegral.lean#L28-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCoprimeMulIsIntegral.lean#L28-L67

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_4b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoprimeMulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
noncomputable section
open GlobalTheory GlobalTheory.KerTie GlobalTheory.KerTie.MuqUnit

theorem GlobalTheory.KerTie.MuqUnit.exists_coprime_mul_isIntegral {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) (x : K)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ M : ℕ, M.Coprime p ∧ IsIntegral ℤ ((M : K) * x) := by sorry
