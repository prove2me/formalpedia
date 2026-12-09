-- Prove2me | Theorems.hex_1b.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_incl_ct_mul_apply_4d4745a96590
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_incl_ct_mul_apply_4d4745a96590
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:35:40.196613+00:00
-- url     : https://prove2.me/theorems/1b1e100a-9200-5da2-80c0-6f14deeb315d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames incl ct mul apply 4d4745a96590: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames incl ct mul apply 4d4745a9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames incl ct mul apply 4d4745a96590 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames incl ct mul apply 4d4745a96590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L235-L237

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_d6.hex_d5.Def_GroundTheory_PAdicHodge_Admissible
import Definitions.hex_6e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermRestrictSmoothModerate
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Frames
open Formalism.REAL
variable {n n' : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_incl_ct_mul_apply_4d4745a96590 (e : Fin n' → Fin n) {m : Type} (Y : Matrix (Fin n) m ℂ) (a : Fin n') (c : m) :
    ((incl e)ᴴ * Y) a c = Y (e a) c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Frames».«incl_ct_mul_apply» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_incl_ct_mul_apply_4d4745a96590
