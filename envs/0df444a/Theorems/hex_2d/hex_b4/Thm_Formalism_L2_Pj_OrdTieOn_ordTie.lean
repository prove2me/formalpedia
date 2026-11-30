-- Prove2me | Theorems.hex_2d.hex_b4.Thm_Formalism_L2_Pj_OrdTieOn_ordTie
-- name    : Formalism.L2.Pj.OrdTieOn.ordTie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:26.950262+00:00
-- url     : https://prove2.me/theorems/2db42a3a-3605-5ca9-9e1e-1be1f84be51d
-- title:
--   Ord Tie On: ord Tie
-- statement:
--   The Ord Tie On construction uses the ord Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NumericalH1Condition.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NumericalH1Condition.lean#L44-L49

import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_76.hex_80.Def_Formalism_LocalToGlobal_ProjectiveLattices_NumericalH1Condition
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.OrdTieOn.ordTie {h : GenFrEx Xo c} {δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ}
    {cls : ∀ (T : CDVR) (ι : c.F →+* T.Fr), IntFr Xo c T ι → Prop} {PY : HeightOneSpectrum (𝓞 c.F) → Type}
    {lies : ∀ la (T : CDVR) (ι : c.F →+* T.Fr), IntFr Xo c T ι → PY la → Prop}
    (H : OrdTieOn h δ cls PY lies) : OrdTie h δ cls PY lies := by sorry
