-- Prove2me | Theorems.hex_40.hex_31.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiffAt_mul__5588fe3e59fb
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiffAt_mul__5588fe3e59fb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:23:50.050061+00:00
-- url     : https://prove2.me/theorems/40315ce5-ed01-58d0-b0aa-f9440eea8581
-- title:
--   P2 M Positivity Theory Rg Sw HSt CRSec cont Diff At mul  5588fe3e59fb: P2 M Positivity Theory Rg Sw HSt CRSec cont Diff At mul  5588fe3e59fb
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt CRSec cont Diff At mul  5588fe3e59fb construction uses the P2 M Positivity Theory Rg Sw HSt CRSec cont Diff At mul  5588fe3e59fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CRSecA.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CRSecA.lean#L28-L37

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

theorem P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiffAt_mul__5588fe3e59fb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
    {f g : E → Matrix ι ι ℂ} {x : E} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y * g y) x := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CRSec».«contDiffAt_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_CRSec_contDiffAt_mul__5588fe3e59fb
