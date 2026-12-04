-- Prove2me | Theorems.hex_25.hex_e9.Thm_PositivityTheory_SiegelWeilFormula_Krd_frame_of_sig
-- name    : PositivityTheory.SiegelWeilFormula.Krd.frame_of_sig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:23.288482+00:00
-- url     : https://prove2.me/theorems/25e9eb77-82f4-5404-9557-1516d8e56cf8
-- title:
--   Krd: frame of sig
-- statement:
--   The Krd construction uses the frame of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/FrameOfSig.lean#L46-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/FrameOfSig.lean#L46-L76

import Definitions.hex_ce.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RdExOf
import Definitions.hex_82.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_FrameOfSig
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Krd.frame_of_sig {m r s : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (h : HasSig M r s) (h0 : min r s = 0) :
    ∃ (f : GL (Fin m) ℂ) (sg : ℤˣ), f.1.transpose * M * f.1.map star = ((sg : ℤ) : ℂ) • 1 := by sorry
