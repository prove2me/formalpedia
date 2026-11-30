-- Prove2me | Theorems.hex_04.hex_af.Thm_GlobalTheory_Reg_UnitBall_core
-- name    : GlobalTheory.Reg.UnitBall.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:34:45.100498+00:00
-- url     : https://prove2.me/theorems/04afaeae-140e-53f2-b71a-884afef20b43
-- title:
--   Unit Ball: core
-- statement:
--   The Unit Ball construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L33-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean#L33-L152

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall

theorem GlobalTheory.Reg.UnitBall.core {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {ϖ : O}
    (hU : IsUnif A ϖ) [∀ ζ : Pts O A, IsDVRAt ζ] [Finite (Pts O A)] [Module.Finite O ↥(As O A)]
    (C : Subalgebra O A) (hC : C ≤ As O A)
    {ι : Type} {Ω : ι → Type} [∀ Z, Field (Ω Z)] (Zc : Pts O A → ι) {U : Pts O A → Type} [∀ ζ, Field (U ζ)]
    (v : ∀ ζ, Valuation (U ζ) (WithZero (Multiplicative ℤ))) (φ : ∀ ζ, A →+* U ζ) (jz : ∀ ζ, Ω (Zc ζ) →+* U ζ)
    (hord : ∀ ζ x, (φ ζ x = 0 ∧ ord ϖ ζ x = ⊤) ∨
      ∃ n : ℤ, v ζ (φ ζ x) = WithZero.exp (-n) ∧ ord ϖ ζ x = (n : WithTop ℤ))
    (hconst : ∀ a : ∀ Z, Ω Z, (∀ ζ, v ζ (jz ζ (a (Zc ζ))) ≤ 1) → ∃ c ∈ C, ∀ ζ, φ ζ c = jz ζ (a (Zc ζ)))
    (hgen : ∀ ζ, ∃ a, v ζ (jz ζ a) = WithZero.exp 1)
    (hsep : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' →
      ∃ a : ∀ Z, Ω Z, v ζ (jz ζ (a (Zc ζ))) < 1 ∧ v ζ' (jz ζ' (a (Zc ζ'))) = 1)
    (hres : ∀ ζ, ∃ Tz : Set (U ζ), (∀ u ∈ Tz, ∃ c ∈ C, φ ζ c = u) ∧ ∀ b ∈ As O A,
      ∃ a ∈ Subring.closure ({u | u ∈ Set.range (jz ζ) ∧ v ζ u ≤ 1} ∪ Tz),
      ∃ d ∈ Subring.closure ({u | u ∈ Set.range (jz ζ) ∧ v ζ u ≤ 1} ∪ Tz),
        v ζ d = 1 ∧ v ζ (φ ζ b * d - a) < 1) :
    As O A ≤ C := by sorry
