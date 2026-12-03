-- Prove2me | Theorems.hex_40.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__prod_embTau_eq_one_of_torsion_3fed5ee1ab88
-- name    : P2M_Formalism_BasicNotions_Examples__prod_embTau_eq_one_of_torsion_3fed5ee1ab88
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:51.017584+00:00
-- url     : https://prove2.me/theorems/40d05170-f220-58f4-9891-fb630d536e59
-- title:
--   P2 M Formalism Basic Notions Examples  prod emb Tau eq one of torsion 3fed5ee1ab88: P2 M Formalism Basic Notions Examples  prod emb Tau eq one of torsion 3fed5ee1ab88
-- statement:
--   The P2 M Formalism Basic Notions Examples  prod emb Tau eq one of torsion 3fed5ee1ab88 construction uses the P2 M Formalism Basic Notions Examples  prod emb Tau eq one of torsion 3fed5ee1ab88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L148-L149

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__prod_embTau_eq_one_of_torsion_3fed5ee1ab88 : ∀ x : H.E, (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → ∏ τ : Tau, embTau H eTau τ x = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«prod_embTau_eq_one_of_torsion» := P2M_Formalism_BasicNotions_Examples__prod_embTau_eq_one_of_torsion_3fed5ee1ab88
