-- Prove2me | Theorems.hex_0c.hex_5b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_rigid
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.rigid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:24:57.97648+00:00
-- url     : https://prove2.me/theorems/0c5bc35e-0867-5938-aae6-141e421f322f
-- title:
--   Uniq: rigid
-- statement:
--   The Uniq construction uses the rigid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L216-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L216-L245

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.rigid {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → (VS D).V)
    (hM : (Matrix.of fun j i => (VS D).hT (v j) (v i)).det ≠ 0) (X : Submodule D.host.E (VS D).V)
    (hX : X ≤ Submodule.span D.host.E (Set.range v)) (a b : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (ha : ∀ x y, (VS D).hT (a x) (a y) = (VS D).hT x y) (hb : ∀ x y, (VS D).hT (b x) (b y) = (VS D).hT x y)
    (haX : ∀ w, (∀ x ∈ X, (VS D).hT x w = 0) → a w - w ∈ X) (hbX : ∀ w, (∀ x ∈ X, (VS D).hT x w = 0) → b w - w ∈ X)
    (hafix : ∀ x ∈ X, a x = x) (hab : ∀ j, a (v j) = b (v j)) : a = b := by sorry
