-- Prove2me | Theorems.hex_00.hex_ea.Thm_GlobalTheory_StabDecInf_stab_decomp_at
-- name    : GlobalTheory.StabDecInf.stab_decomp_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:10:15.073337+00:00
-- url     : https://prove2.me/theorems/00eae13b-e200-5f61-839c-bdcbf4890896
-- title:
--   Stab Dec Inf: stab decomp at
-- statement:
--   The Stab Dec Inf construction uses the stab decomp at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicFixedVectorDecomposition.lean#L83-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicFixedVectorDecomposition.lean#L83-L115

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_ec.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerate
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitian
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_ad.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicFixedVectorDecomposition
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabDecInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.StabDecInf.stab_decomp_at {R : Type} [Zero R] (ev : AF F → R) {σ : E →ₐ[F] E} {B : Base F E} {n n₁ : ℕ} {X : Spc F E n}
    {X₁ : Spc F E n₁} {H : Plane E n n₁} {r s i₀ i₁ : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s)
    (hdet : X₁.J.det ≠ 0) (hA : H.IsAdapted σ B X X₁ i₀ i₁) (p : UA σ X.J) (hp : p ∈ UAt σ X ev)
    (hpx : mat p *ᵥ incV F H.x = incV F H.x) :
    ∃ (u m : UA σ X.J) (g₀ : UA σ X₁.J), u ∈ unip σ X H ∧ u ∈ UAt σ X ev ∧
      IsLevi (W₁ := X₁) H 1 g₀ m ∧ m ∈ UAt σ X ev ∧ g₀ ∈ UAt σ X₁ ev ∧ p = u * m := by sorry
