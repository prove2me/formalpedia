-- Prove2me | Theorems.hex_02.hex_27.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt__D_smul__5126fabe7d5f
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt__D_smul__5126fabe7d5f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:37:53.314159+00:00
-- url     : https://prove2.me/theorems/02275155-dd3e-5c4b-a259-1c4aa047df3b
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt  D smul  5126fabe7d5f: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt  D smul  5126fabe7d
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt  D smul  5126fabe7d5f construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt  D smul  5126fabe7d5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RToolModDStab.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RToolModDStab.lean#L25-L28

import Definitions.hex_24.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_Step1KillXList
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_b3.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RToolModDStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
open Polynomial
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt__D_smul__5126fabe7d5f (g : W.Gam) (a : LetA O n) (x : W.DD T) :
    W.γD T g (a • x) = W.γA g a • W.γD T g x := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«ExtensionLemmaAlt».«γD_smul'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt__D_smul__5126fabe7d5f
