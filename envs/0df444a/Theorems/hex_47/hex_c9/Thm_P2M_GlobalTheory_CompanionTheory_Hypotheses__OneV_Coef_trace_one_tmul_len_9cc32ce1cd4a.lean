-- Prove2me | Theorems.hex_47.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_trace_one_tmul_len_9cc32ce1cd4a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_trace_one_tmul_len_9cc32ce1cd4a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:47:44.788364+00:00
-- url     : https://prove2.me/theorems/47c90d06-d1b0-5c95-8861-653665989980
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef trace one tmul len 9cc32ce1cd4a: P2 M Global Theory Companion Theory Hypotheses  One V Coef trace one tmul len 9cc32ce1cd4a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef trace one tmul len 9cc32ce1cd4a construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef trace one tmul len 9cc32ce1cd4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SubQRMemIntegers.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SubQRMemIntegers.lean#L15-L18

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f4.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittOEv
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SubQRMemIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef
open Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.NcS.KfOrbPf Formalism.L2.SG.Pf.NcS.IntWittPf

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_trace_one_tmul_len_9cc32ce1cd4a {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Algebra.trace R (R ⊗[F] E) ((1 : R) ⊗ₜ[F] e) = algebraMap F R (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«trace_one_tmul_len» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_trace_one_tmul_len_9cc32ce1cd4a
