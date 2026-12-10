-- Prove2me | Theorems.hex_36.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_colPsiS_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.colPsiS_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T01:03:51.696577+00:00
-- url     : https://prove2.me/theorems/36f4b693-f605-5912-85ce-fd9e72d60218
-- title:
--   Pf: col Psi S X
-- statement:
--   The Pf construction uses the col Psi S X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProd.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProd.lean#L29-L34

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ) (I'' : ℤ → Finset (Fin X.m))

theorem Formalism.MainNotions.ColumnSystems.Pf.colPsiS_X (t : Fin (2 * segS X.TT j + 1 + 1)) (v : Fin (1 + X.m)) :
    colPsiS X O j (MvPolynomial.X (t, v)) = (MvPolynomial.X (phiS X j (t, v)) : RHH O X) ^ PS X j t := by sorry
