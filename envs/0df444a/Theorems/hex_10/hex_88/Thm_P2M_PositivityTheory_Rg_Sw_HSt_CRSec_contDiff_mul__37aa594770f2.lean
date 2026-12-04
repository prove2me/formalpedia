-- Prove2me | Theorems.hex_10.hex_88.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiff_mul__37aa594770f2
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiff_mul__37aa594770f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:22.692422+00:00
-- url     : https://prove2.me/theorems/1088180a-5d5b-5cca-80d7-cfb5825dab21
-- title:
--   P2 M Positivity Theory Rg Sw HSt CRSec cont Diff mul  37aa594770f2: P2 M Positivity Theory Rg Sw HSt CRSec cont Diff mul  37aa594770f2
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt CRSec cont Diff mul  37aa594770f2 construction uses the P2 M Positivity Theory Rg Sw HSt CRSec cont Diff mul  37aa594770f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CRSecA.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CRSecA.lean#L39-L42

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_eb.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_HermRealSmul
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_98.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CRSecA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CRSec
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiff_mul__37aa594770f2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
    {f g : E → Matrix ι ι ℂ} {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => f y * g y) := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CRSec».«contDiff_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiff_mul__37aa594770f2
