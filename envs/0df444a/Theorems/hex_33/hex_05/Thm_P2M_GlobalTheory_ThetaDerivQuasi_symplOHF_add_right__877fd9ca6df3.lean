-- Prove2me | Theorems.hex_33.hex_05.Thm_P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_right__877fd9ca6df3
-- name    : P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_right__877fd9ca6df3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:13:23.194545+00:00
-- url     : https://prove2.me/theorems/33059387-67c3-5a17-a560-bb85cd390215
-- title:
--   P2 M Global Theory Theta Deriv Quasi sympl OHF add right  877fd9ca6df3: P2 M Global Theory Theta Deriv Quasi sympl OHF add right  877fd9ca6df3
-- statement:
--   The P2 M Global Theory Theta Deriv Quasi sympl OHF add right  877fd9ca6df3 construction uses the P2 M Global Theory Theta Deriv Quasi sympl OHF add right  877fd9ca6df3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivHeisenbergCMThetaQuasiInvariantRational.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivHeisenbergCMThetaQuasiInvariantRational.lean#L22-L25

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_24.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivHeisenbergCMThetaQuasiInvariantRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDerivQuasi
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_right__877fd9ca6df3 (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E)
    (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E) (x y y' : WOF F E nS nT) :
    symplOHF σ JS JT xi0 x (y + y') = symplOHF σ JS JT xi0 x y + symplOHF σ JS JT xi0 x y' := by sorry

alias «GlobalTheory».«ThetaDerivQuasi».«symplOHF_add_right'» := P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_right__877fd9ca6df3
