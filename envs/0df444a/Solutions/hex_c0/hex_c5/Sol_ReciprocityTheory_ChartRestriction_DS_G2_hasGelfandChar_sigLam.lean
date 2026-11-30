-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.hasGelfandChar_sigLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:44:22.232171+00:00
-- url     : https://prove2.me/submissions/7a505c04-426a-497c-9a60-318880312b63

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_8e.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamKTypeBounds
import Definitions.hex_a5.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_InfChar
import Definitions.hex_2f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamEquivData
import Definitions.hex_e0.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsKfin
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Theorems.hex_65.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_gelfand_comm
import Theorems.hex_6c.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_icxGood_anti
import Theorems.hex_40.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_icxGood_eab
import Theorems.hex_dc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_icxGood_gelfand
import Theorems.hex_1a.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_icx_anti_comm
import Theorems.hex_af.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_icx_genSub_eigen
import Theorems.hex_a5.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_icx_good_datum
import Theorems.hex_03.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_icx_val
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_a9.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_mem_datumV_iff
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (hG : ∀ (k : ℕ) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      S7.opGelfand (S7.rightE ε) k Ψ g = gval (icShift lam) k • Ψ g ∧
        S7.opGelfand (S7.rightEanti ε) k Ψ g = gval (icShift (-lam)) k • Ψ g) :
    HasGelfandChar (smE ε (rreg ε)) lam (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)) := by
  have hE : IsGlRep (smE ε (rreg ε)) := (isDerivedOn_smE (rreg_isURepOn ε)).glRep
  intro k x hx
  have hdat : ∀ y ∈ datumV ε Ψ v₀, gelfand (smE ε (rreg ε)) k y = gval (icShift lam) k • y ∧
      gelfand (antiE (smE ε (rreg ε))) k y = gval (icShift (-lam)) k • y := by
    intro y hy
    obtain ⟨v, hv⟩ := (mem_datumV_iff hP v₀ y).1 hy
    have hg := icx_good_datum hP hv
    exact ⟨icx_val (icxGood_gelfand (smE ε (rreg ε)) (S7.rightE ε) (fun a b _ _ h => icxGood_eab h a b) hg k)
        hv _ fun g hg' => (hG k g hg').1,
      icx_val (icxGood_gelfand (antiE (smE ε (rreg ε))) (S7.rightEanti ε) (fun a b _ _ h => icxGood_anti h a b) hg k)
        hv _ fun g hg' => (hG k g hg').2⟩
  exact ⟨icx_genSub_eigen _ _ _ _ (fun a b => (gelfand_comm hE k a b).symm) (fun y hy => (hdat y hy).1) x hx,
    icx_genSub_eigen _ _ _ _ (fun a b => icx_anti_comm hE k a b) (fun y hy => (hdat y hy).2) x hx⟩
end ReciprocityTheory.ChartRestriction.DS.G2
