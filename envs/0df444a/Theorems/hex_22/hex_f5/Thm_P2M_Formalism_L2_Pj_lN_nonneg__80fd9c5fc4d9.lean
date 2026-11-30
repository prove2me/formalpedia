-- Prove2me | Theorems.hex_22.hex_f5.Thm_P2M_Formalism_L2_Pj_lN_nonneg__80fd9c5fc4d9
-- name    : P2M_Formalism_L2_Pj_lN_nonneg__80fd9c5fc4d9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:05.825217+00:00
-- url     : https://prove2.me/theorems/22f523bf-9169-5d9d-9a15-4443eefc7a60
-- title:
--   P2 M Formalism L2 Pj l N nonneg  80fd9c5fc4d9: P2 M Formalism L2 Pj l N nonneg  80fd9c5fc4d9
-- statement:
--   The P2 M Formalism L2 Pj l N nonneg  80fd9c5fc4d9 construction uses the P2 M Formalism L2 Pj l N nonneg  80fd9c5fc4d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HtXfer.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HtXfer.lean#L16-L21

import Definitions.hex_9d.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HeightsOfHtConcl
import Definitions.hex_d7.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GenericSectionOfAxioms
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.HeightData NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra B.KO (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra B.KO (A c)]
  [∀ c, Algebra (𝓞 B.KO) (A c)] {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}

theorem P2M_Formalism_L2_Pj_lN_nonneg__80fd9c5fc4d9 (K : Type) [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Formalism.MainNotions.Gaps.HeightData.lN K la := by sorry

alias «Formalism».«L2».«Pj».«lN_nonneg'» := P2M_Formalism_L2_Pj_lN_nonneg__80fd9c5fc4d9
