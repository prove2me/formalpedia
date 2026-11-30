-- Prove2me | Theorems.hex_46.hex_54.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_gammaD_smul_letA__da29360253f2
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_gammaD_smul_letA__da29360253f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:23.704299+00:00
-- url     : https://prove2.me/theorems/46545df0-23c8-5290-83e0-32fcbe9d11a0
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt gamma D smul let A  da29360253f2: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt gamma D
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt gamma D smul let A  da29360253f2 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt gamma D smul let A  da29360253f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L25-L29

import Definitions.hex_24.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_Step1KillXList
import Definitions.hex_b5.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_PadicValNatFactorialSucc
import Definitions.hex_ef.hex_d3.Def_Formalism_SharpRestriction_LevelLetterCocycles_MultVNonneg
import Definitions.hex_27.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentSmul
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

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_gammaD_smul_letA__da29360253f2 (g : W.Gam) (a : LetA O n) (x : W.DD T) :
    W.γD T g (a • x) = W.γA g a • W.γD T g x := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«ExtensionLemmaAlt».«gammaD_smul_letA'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_gammaD_smul_letA__da29360253f2
