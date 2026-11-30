-- Prove2me | Theorems.hex_31.hex_6e.Thm_P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad
-- name    : P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:07:35.323114+00:00
-- url     : https://prove2.me/theorems/316ed8b9-e372-54ab-826d-b601b8650d26
-- title:
--   P2 M Formalism Main Notions N Ln34 Descent Valuation u3down Pf cc    4f8eb1550dad: P2 M Formalism Main Notions N Ln34 Descent Valuation u3down Pf cc    4f8eb1550dad
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Descent Valuation u3down Pf cc    4f8eb1550dad construction uses the P2 M Formalism Main Notions N Ln34 Descent Valuation u3down Pf cc    4f8eb1550dad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3downPfFildRConst.lean#L249-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3downPfFildRConst.lean#L249-L253

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) (π' : LetA O n) (s' : ℕ)
    (w : (LetA O n)ˣ) (hw : π' = (w : LetA O n) * letπ ^ s') :
    PowerSeries.constantCoeff (W.lev c ζ π') ≠ 0 := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«DescentValuation».«u3downPf_cc_π'» := P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad
