-- Prove2me | Theorems.hex_41.hex_43.Thm_GlobalTheory_UPel_HT_ES_KerFin_tangent_line
-- name    : GlobalTheory.UPel.HT.ES.KerFin.tangent_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:51:07.421009+00:00
-- url     : https://prove2.me/theorems/4143aeaa-d509-544e-a7bf-a73ad2c8f7d1
-- title:
--   Ker Fin: tangent line
-- statement:
--   The Ker Fin construction uses the tangent line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L268-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L268-L429

import Mathlib
import Definitions.hex_60.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcPowRight
import Definitions.hex_41.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionExtOfApplyEq
import Definitions.hex_91.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealFactorIff
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPowLe
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomEqOfCompEqId
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFixLine
import Definitions.hex_99.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapMemMaximalIdealIff
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyOfDegreeIntActionHarrisTaylor
import Definitions.hex_a2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroup
import Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKernelsPIsogeniesHarrisTaylorCharP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerFin
open GlobalTheory.HTLieFix

theorem GlobalTheory.UPel.HT.ES.KerFin.tangent_line {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
    (hm : D.m = 1) {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (β : R →+* k) (o : Obj b N (spMap β))
    (r : ℤ) (hr : β b.ρ = r) (L : ℕ) (e : 𝓞 D.F) (he : ∀ i j, β (b.t i e) ≠ 0 → β (b.t j e) ≠ 0 → i = j)
    (v₁ v₂ : epsR k ⟶ o.A) (ht₁ : IsTangent v₁) (ht₂ : IsTangent v₂)
    (hk₁ : v₁ ≫ o.act.act (algebraMap (𝓞 D.F) D.O ((D.ω - r) ^ L)) = 1)
    (hk₂ : v₂ ≫ o.act.act (algebraMap (𝓞 D.F) D.O ((D.ω - r) ^ L)) = 1)
    (hf₁ : v₁ ≫ o.act.act (algebraMap (𝓞 D.F) D.O (1 - e)) = 1)
    (hf₂ : v₂ ≫ o.act.act (algebraMap (𝓞 D.F) D.O (1 - e)) = 1) :
    ∃ c : k, v₁.left = spMap (epsScaleR c) ≫ v₂.left ∨ v₂.left = spMap (epsScaleR c) ≫ v₁.left := by sorry
