-- Prove2me | Theorems.hex_22.hex_d7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_abs_tprod_sub_one_le_0ddbf60d19fd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_abs_tprod_sub_one_le_0ddbf60d19fd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:09:00.170206+00:00
-- url     : https://prove2.me/theorems/22d7b878-3bd5-53d6-87a3-fbd069bee1bb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Tail Product abs tprod sub one le 0ddbf60d19fd: P2 M Global Theory Companion Theory Hypotheses  One V Tail Product abs tprod sub one le 0ddbf60d19
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Tail Product abs tprod sub one le 0ddbf60d19fd construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Tail Product abs tprod sub one le 0ddbf60d19fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentity.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentity.lean#L30-L53

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_a1.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.TailProduct

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_abs_tprod_sub_one_le_0ddbf60d19fd {κ : Type} (f : κ → ℝ)
    (hs : Summable (fun v => |f v - 1|)) :
    |(∏' v, f v) - 1| ≤ Real.exp (∑' v, |f v - 1|) - 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«TailProduct».«abs_tprod_sub_one_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_abs_tprod_sub_one_le_0ddbf60d19fd
