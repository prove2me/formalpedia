-- Prove2me | Theorems.hex_3c.hex_95.Thm_Formalism_L2_SG_Pf_LsNc5_pair_of_X
-- name    : Formalism.L2.SG.Pf.LsNc5.pair_of_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:09.974166+00:00
-- url     : https://prove2.me/theorems/3c95a03a-6844-5f8e-bcc1-a825c2b8da0f
-- title:
--   Ls Nc5: pair of X
-- statement:
--   The Ls Nc5 construction uses the pair of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L33-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L33-L78

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.LsNc5.pair_of_X {g : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ} {x : Fin X.B.I.n → ℂ}
    (hx : (g - 1) *ᵥ x ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS})) (y : Fin X.B.I.n → ℂ) :
    hJ (X.B.I.ε v) (g *ᵥ x) y = hJ (X.B.I.ε v) x y +
      ∑ c, star (hJ (X.B.I.ε v) (fV X v c) ((g - 1) *ᵥ x)) * hJ (X.B.I.ε v) (eV X v c) y := by sorry
