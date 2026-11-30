-- Prove2me | Theorems.hex_01.hex_b7.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__D_eq_15af39f9727d
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__D_eq_15af39f9727d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:27:33.424551+00:00
-- url     : https://prove2.me/theorems/01b77f02-4d7f-50a6-8346-c036ca7f8454
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Nin Q sum  D eq 15af39f9727d: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Nin Q sum  D eq 15af39f9727d
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Nin Q sum  D eq 15af39f9727d construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Nin Q sum  D eq 15af39f9727d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmaDN0OfAdmits.lean#L357-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LemmaDN0OfAdmits.lean#L357-L359

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
import Definitions.hex_38.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfMemSum
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__D_eq_15af39f9727d (T : LocLat G Qp LL O) (x : W.DD T) (hx : ∀ δ ∈ W.DelF, W.γD T δ x = x) :
    (∑ δ ∈ W.DelF, W.γD T δ x) = W.DelF.card • x := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«NinQ».«sum_γD_eq» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_sum__D_eq_15af39f9727d
