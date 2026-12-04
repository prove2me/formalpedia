-- Prove2me | Theorems.hex_3b.hex_fd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_unipotent_lattice_fixer_props
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.unipotent_lattice_fixer_props
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:58.80494+00:00
-- url     : https://prove2.me/theorems/3bfda514-5287-523a-84e3-7b28a87c2c2d
-- title:
--   Uniq: unipotent lattice fixer props
-- statement:
--   The Uniq construction uses the unipotent lattice fixer props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L295-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L295-L302

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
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
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.unipotent_lattice_fixer_props {Λ : Submodule (𝓞 D.host.E) (VS D).V} {k : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hk : k ∈ N0 F0 Λ) :
    (∀ x y, (VS D).hT (k x) (k y) = (VS D).hT x y) ∧ (k : (VS D).V → (VS D).V) '' Λ = Λ ∧
      (∀ w, (∀ x ∈ F0.X, (VS D).hT x w = 0) → k w - w ∈ F0.X) ∧ (∀ a, k (F0.e a) = F0.e a) ∧ k F0.z = F0.z := by sorry
