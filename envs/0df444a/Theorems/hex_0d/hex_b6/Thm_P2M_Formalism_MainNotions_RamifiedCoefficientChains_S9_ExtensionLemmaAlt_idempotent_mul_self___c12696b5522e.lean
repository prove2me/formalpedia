-- Prove2me | Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_idempotent_mul_self___c12696b5522e
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_idempotent_mul_self___c12696b5522e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:24.969691+00:00
-- url     : https://prove2.me/theorems/0db6bded-25be-56fc-8134-8c4c3756ecac
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt idempotent mul self   c12696b5522e: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt idempo
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt idempotent mul self   c12696b5522e construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt idempotent mul self   c12696b5522e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentSmul.lean#L31-L35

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

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_idempotent_mul_self___c12696b5522e (c : ZMod n) : (letE c : LetA O n) * letE c = letE c := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«ExtensionLemmaAlt».«idempotent_mul_self''» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_idempotent_mul_self___c12696b5522e
