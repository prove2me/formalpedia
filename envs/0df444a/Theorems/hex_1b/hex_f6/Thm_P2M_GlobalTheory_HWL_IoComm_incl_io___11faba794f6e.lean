-- Prove2me | Theorems.hex_1b.hex_f6.Thm_P2M_GlobalTheory_HWL_IoComm_incl_io___11faba794f6e
-- name    : P2M_GlobalTheory_HWL_IoComm_incl_io___11faba794f6e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:34.096594+00:00
-- url     : https://prove2.me/theorems/1bf6bc42-ad64-5368-a36e-9d2afb7fc55a
-- title:
--   P2 M Global Theory HWL Io Comm incl io   11faba794f6e: P2 M Global Theory HWL Io Comm incl io   11faba794f6e
-- statement:
--   The P2 M Global Theory HWL Io Comm incl io   11faba794f6e construction uses the P2 M Global Theory HWL Io Comm incl io   11faba794f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L73-L76

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionLayerIoCommutesFrobeniusGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoComm
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
  {R : WSer Γ} (I : IoS AI R)

theorem P2M_GlobalTheory_HWL_IoComm_incl_io___11faba794f6e (g : ↥(GK K)) (a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) :
    inclR LL (I.io (letγ (R.γ₀ (Γ.resΓ g)) a)) = AI.gRW LL (g : GQ l) (inclR LL (I.io a)) := by sorry

alias «GlobalTheory».«HWL».«IoComm».«incl_io_γ» := P2M_GlobalTheory_HWL_IoComm_incl_io___11faba794f6e
