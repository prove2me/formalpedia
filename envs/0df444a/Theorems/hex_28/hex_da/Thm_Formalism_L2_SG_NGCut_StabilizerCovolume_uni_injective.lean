-- Prove2me | Theorems.hex_28.hex_da.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_uni_injective
-- name    : Formalism.L2.SG.NGCut.StabilizerCovolume.uni_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:03.975827+00:00
-- url     : https://prove2.me/theorems/28da90a7-9510-5ae3-828a-309c78f4c895
-- title:
--   Stabilizer Covolume: uni injective
-- statement:
--   The Stabilizer Covolume construction uses the uni injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UniInjective.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UniInjective.lean#L26-L40

import Mathlib
import Definitions.hex_c2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
variable {P : Type} [Fintype P] (ht : P → ℕ)

theorem Formalism.L2.SG.NGCut.StabilizerCovolume.uni_injective {A : (P → ℂ) →ₗ[ℂ] (P → ℂ)} (hA : IsUni ht A) : Function.Injective A := by sorry
