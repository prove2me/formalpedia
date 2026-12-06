-- Prove2me | Theorems.hex_34.hex_09.Thm_GlobalTheory_Core_Rk_HgtFin_hgtFin_ioH_le_one
-- name    : GlobalTheory.Core.Rk.HgtFin.hgtFin_ioH_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:31:38.746676+00:00
-- url     : https://prove2.me/theorems/34093c02-ef58-553e-966b-1bec2a6b7c8a
-- title:
--   Hgt Fin: hgt Fin io H le one
-- statement:
--   The Hgt Fin construction uses the hgt Fin io H le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelHeightFinitePlaceDoublingEmbeddingLeOne.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelHeightFinitePlaceDoublingEmbeddingLeOne.lean#L112-L121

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

theorem GlobalTheory.Core.Rk.HgtFin.hgtFin_ioH_le_one {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} (hQ : Q = dblGram finSumFinEquiv J) (L : Submodule (𝓞 E) (Fin n → E))
    [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F)) (y : GLoc σ J v) :
    hgtFin σ Q L v (ioH _ σ hQ (y, 1)) ≤ 1 := by sorry
