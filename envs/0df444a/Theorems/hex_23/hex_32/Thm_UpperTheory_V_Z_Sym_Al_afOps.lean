-- Prove2me | Theorems.hex_23.hex_32.Thm_UpperTheory_V_Z_Sym_Al_afOps
-- name    : UpperTheory.V.Z.Sym.Al.afOps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:52:46.874383+00:00
-- url     : https://prove2.me/theorems/23321f40-a05a-5f8e-8e8a-324c82b767d4
-- title:
--   Al: af Ops
-- statement:
--   The Al construction uses the af Ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/SecMemLev.lean#L139-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/SecMemLev.lean#L139-L172

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_74.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_Factor
import Definitions.hex_3d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_SecSpec
import Definitions.hex_b1.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_SpanKeep
import Definitions.hex_2a.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_HkEqUOp
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FinFacts
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_3d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_SecMemLev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_63.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_iw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL Formalism.BasicNotions
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Al

theorem UpperTheory.V.Z.Sym.Al.afOps :
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (R : Representation ℂ (InfinitePlace L → GL (Fin n) ℂ) V) (U : Subgroup (UA L n)), U ≤ Kall L n → ∀ S : Finset (Plc L), Places (S : Set (Plc L)) →
        (∀ w ∈ S, locU n w ⊓ Kall L n ≤ U) →
        ∃ u : ∀ w : Plc L, (Fin n → (Kw w)ˣ) → Module.End ℂ (AF R (lev U S iw)),
          (∀ w ∈ S, ∀ d, AlgebraTools.Dom d → ∀ φ, ((u w d φ : AF R (lev U S iw)) : UA L n → V) = op w (iw w) d φ) ∧
          (∀ w ∈ S, ∀ d d', AlgebraTools.Dom d → AlgebraTools.Dom d' → u w (d * d') = u w d * u w d') ∧
          (∀ w ∈ S, ∀ d, (∀ i, d i ∈ Hi.Uo (Kw w)) → u w d = 1) ∧
          ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∀ d d', AlgebraTools.Dom d → AlgebraTools.Dom d' → Commute (u w d) (u w' d') := by sorry
