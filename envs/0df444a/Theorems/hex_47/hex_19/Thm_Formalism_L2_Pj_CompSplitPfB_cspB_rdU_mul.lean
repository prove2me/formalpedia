-- Prove2me | Theorems.hex_47.hex_19.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_rdU_mul
-- name    : Formalism.L2.Pj.CompSplitPfB.cspB_rdU_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:38.983553+00:00
-- url     : https://prove2.me/theorems/47197ec6-53c5-5b9e-95bc-d56293519f86
-- title:
--   Comp Split Pf B: csp B rd U mul
-- statement:
--   The Comp Split Pf B construction uses the csp B rd U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompSplitPfB.lean#L280-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompSplitPfB.lean#L280-L287

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
open Classical

theorem Formalism.L2.Pj.CompSplitPfB.cspB_rdU_mul {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r) (g : Rul Xo c) :
    rdU U (cspB_rule Xo c C hC * g) = fun k => rdU U (cspB_rule Xo c C hC) k * rdU U g k := by sorry
