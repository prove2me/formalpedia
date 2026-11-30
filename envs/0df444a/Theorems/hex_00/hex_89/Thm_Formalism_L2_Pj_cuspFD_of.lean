-- Prove2me | Theorems.hex_00.hex_89.Thm_Formalism_L2_Pj_cuspFD_of
-- name    : Formalism.L2.Pj.cuspFD_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:46.865074+00:00
-- url     : https://prove2.me/theorems/0089f568-9ae8-5824-b3f1-0f885abceaac
-- title:
--   Pj: cusp FD of
-- statement:
--   The Pj construction uses the cusp FD of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CuspFDOf.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CuspFDOf.lean#L23-L46

import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_9b.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFDOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)

theorem Formalism.L2.Pj.cuspFD_of (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (hI : RdIndep Xo c U σ) (hF : HolFD Xo c U σ) :
    CuspFD Xo c U := by sorry
