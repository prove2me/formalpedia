-- Prove2me | Theorems.hex_25.hex_fb.Thm_GlobalTheory_Core_Rk_HgtFin_absFin_det_le
-- name    : GlobalTheory.Core.Rk.HgtFin.absFin_det_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:30:16.221479+00:00
-- url     : https://prove2.me/theorems/25fb5312-9952-59bf-accf-4c112f8b0a78
-- title:
--   Hgt Fin: abs Fin det le
-- statement:
--   The Hgt Fin construction uses the abs Fin det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelHeightFinitePlaceDoublingEmbeddingLeOne.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelHeightFinitePlaceDoublingEmbeddingLeOne.lean#L56-L67

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletionStatement
import Definitions.hex_2d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBoundAbsLocalLatticeCompletionEntriesStatement
import Definitions.hex_2f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelHeightFinitePlaceDoublingEmbeddingLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.HgtFin
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.Doubling Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Core.Rk.HgtFin.absFin_det_le (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    absFin F v M.det ≤ normFin F v M ^ n := by sorry
