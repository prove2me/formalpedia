-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szc_kType_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:29:02.526178+00:00
-- url     : https://prove2.me/submissions/b52844fc-3ee7-4175-9f91-1c8b0ef69384

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_5e.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayley
import Theorems.hex_fc.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_szc_Kset_UJ
import Theorems.hex_ba.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_szc_stab_iff
import Theorems.hex_44.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_szc_conj_V
import Theorems.hex_3e.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_szc_conj_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {U V : Matrix (Fin n) (Fin n) ℂ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (hU : U ∈ Formalism.REAL.Kset ε)
    (hV : V ∈ Formalism.REAL.Kset ε) (hUV : U * V = 1) (hVU : V * U = 1)
    {Λ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : Formalism.MainNotions.S.IsKTypeOf ε (fun g => σ (U * g * V)) Λ S) : Formalism.MainNotions.S.IsKTypeOf ε σ Λ S := by
  obtain ⟨hfd, hst, hirr, ⟨v, hvS, hv0, hvw⟩, hdom⟩ := hS
  have hst' := (szc_stab_iff hU hV hUV S).mp hst
  refine ⟨hfd, hst', ?_, ?_, ?_⟩
  · intro S' hle hS'
    exact hirr S' hle ((szc_stab_iff hU hV hUV S').mpr hS')
  · refine ⟨σ V v, hst' V hV v hvS, ?_, ?_⟩
    · intro h0
      apply hv0
      have := hσ.2.1 V (szc_Kset_UJ hV) v
      rw [h0, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    · intro θ hθ
      have h1 : σ (U * _ * V) v = _ := hvw θ hθ
      rw [szc_conj_V hσ hU hV hVU hθ, h1, map_smul]
  · intro μ w hw hw0 hww
    refine hdom μ (σ U w) (hst' U hU w hw) ?_ ?_
    · intro h0
      apply hw0
      have := hσ.2.1 U (szc_Kset_UJ hU) w
      rw [h0, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    · intro θ hθ
      show σ (U * _ * V) (σ U w) = _
      rw [szc_conj_U hσ hU hV hVU hθ, hww θ hθ, map_smul]
end ReciprocityTheory.ChartRestriction.DS
