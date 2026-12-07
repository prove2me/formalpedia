-- Prove2me | Theorems.hex_34.hex_41.Thm_GlobalTheory_ThK_OneParamLie_archMat_preserves
-- name    : GlobalTheory.ThK.OneParamLie.archMat_preserves
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:32.660544+00:00
-- url     : https://prove2.me/theorems/34415176-e8f2-5edb-b9ea-62f46ef86478
-- title:
--   One Param Lie: arch Mat preserves
-- statement:
--   The One Param Lie construction uses the arch Mat preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneParameterSkewHermitian.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneParameterSkewHermitian.lean#L30-L51

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.OneParamLie

theorem GlobalTheory.ThK.OneParamLie.archMat_preserves {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {w : InfinitePlace F}
    (τ : EmbOver E w) (g : GArch σ J w) :
    (GlobalTheory.Orb.archMat σ J τ g).conjTranspose * J.map τ.1 * GlobalTheory.Orb.archMat σ J τ g = J.map τ.1 := by sorry
