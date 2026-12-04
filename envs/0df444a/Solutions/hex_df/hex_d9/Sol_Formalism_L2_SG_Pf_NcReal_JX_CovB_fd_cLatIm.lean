-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.fd_cLatIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:07.097411+00:00
-- url     : https://prove2.me/submissions/680a8034-de18-4f63-83fd-f9086673cf6b

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_0b.hex_f2.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_bbF_ne
import Theorems.hex_c3.hex_e9.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_cIm_ne
import Theorems.hex_8e.hex_ea.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_cLatIm_bb
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_06.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_realIdealBlock
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (u : D.what₂.Word) (a : Fin D.R.rS) :
    ∃ F : Set (InfinitePlace X.B.I.F → ℝ), MeasurableSet F ∧
      ∀ z : InfinitePlace X.B.I.F → ℝ, ∃! b : cLat X u (Sum.inr (Sum.inr a)),
        toF X (b : CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)) + z ∈ F := by
  obtain ⟨⟨F₀, hF₀m, hF₀⟩, -⟩ := realIdealBlock X (Units.mk0 (bbF a) (bbF_ne a))
  refine ⟨(fun (y : InfinitePlace X.B.I.F → ℝ) v => y v / cIm X v) ⁻¹' F₀, ?_, ?_⟩
  · refine hF₀m.preimage ?_
    first
      | exact measurable_pi_lambda _ fun v => (measurable_pi_apply v).div_const _
      | measurability
      | fun_prop
  · intro z
    obtain ⟨⟨x, hx⟩, hxF, huniq⟩ := hF₀ (fun v => z v / cIm X v)
    have hmem : (fun v => x v * cIm X v : InfinitePlace X.B.I.F → ℝ) ∈ cLat X u (Sum.inr (Sum.inr a)) :=
      (mem_cLatIm_bb X u a _).2 ⟨x, hx, rfl⟩
    refine ⟨⟨(fun v => x v * cIm X v : InfinitePlace X.B.I.F → ℝ), hmem⟩, ?_, ?_⟩
    · show (fun v => (x v * cIm X v + z v) / cIm X v) ∈ F₀
      convert hxF using 1
      funext v
      show (x v * cIm X v + z v) / cIm X v = x v + z v / cIm X v
      have hc := cIm_ne X v
      field_simp
    · rintro ⟨b, hb⟩ hbF
      obtain ⟨x', hx', rfl⟩ := (mem_cLatIm_bb X u a b).1 hb
      have hbF' : (fun v => (x' v * cIm X v + z v) / cIm X v) ∈ F₀ := hbF
      have h := huniq ⟨x', hx'⟩ (by
        convert hbF' using 1
        funext v
        show x' v + z v / cIm X v = (x' v * cIm X v + z v) / cIm X v
        have hc := cIm_ne X v
        field_simp)
      have hxx : x' = x := congrArg Subtype.val h
      subst hxx
      rfl
end Formalism.L2.SG.Pf.NcReal.JX.CovB
