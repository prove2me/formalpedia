-- Prove2me | Theorems.hex_00.hex_3b.Thm_GlobalTheory_Adelic_HeightExt_mk_algebraMap
-- name    : GlobalTheory.Adelic.HeightExt.mk_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:28.945794+00:00
-- url     : https://prove2.me/theorems/003b79ce-cdcf-5734-8f58-57fdddca1eda
-- title:
--   Height Ext: mk algebra Map
-- statement:
--   The Height Ext construction uses the mk algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeAlgebraMap.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeAlgebraMap.lean#L19-L37

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightExt
open NumberField IsDedekindDomain GlobalTheory.ChowHt GlobalTheory.Adelic
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.Adelic.HeightExt.mk_algebraMap (w : HeightOneSpectrum (𝓞 L)) (x : K) :
    FinitePlace.mk w (algebraMap K L x) = FinitePlace.mk (w.under (𝓞 K)) x ^ locDeg K w := by sorry
