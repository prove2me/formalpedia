-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.wtot_le_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:54:22.584335+00:00
-- url     : https://prove2.me/submissions/e73ea66a-94aa-4982-b8ea-bad2af774c2b

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_39.hex_4b.Thm_Formalism_InvariantFactorPaths_L4_wtot_stable
import Theorems.hex_9d.hex_9e.Thm_Formalism_InvariantFactorPaths_L4_wtot_finW
import Theorems.hex_fb.hex_6d.Thm_Formalism_CountingSumsFrames_GlX_span_hw
import Theorems.hex_f4.hex_35.Thm_Formalism_GM_DimensionMonotonicity_GlW_gS_le
import Theorems.hex_4a.hex_c1.Thm_Formalism_GM_DimensionMonotonicity_GlW_gS_stable
import Theorems.hex_92.hex_70.Thm_Formalism_GM_DimensionMonotonicity_GlW_subset_gS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K s : ℕ}
variable (LL : Letters (K + 1)) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (c : ℤ)
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hs : 1 ≤ s) (hv : LL.vec (Fin.last K) = true) (k0 : Fin q)
    (hk0 : K + 1 ≤ J k0) (hc : M k0 = ((c : ℤ) : WithTop ℤ)) (hmin : ∀ k, K + 1 ≤ J k → M k0 ≤ M k)
    (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1)) (hE : G.E = EX p LL c)
    (hcomp : ∀ μ x m, coeff m (G.comp μ x) = if wtX LL c m = μ then coeff m x else 0) :
    Wtot p LL J M (Fin.last s) ≤ ⨆ la, IsoW G (Wtot p LL J M (Fin.last s)) la := by
  obtain ⟨S, hS⟩ := wtot_finW LL J M c hs hv k0 hk0 hc G hcomp
  have hst := wtot_stable LL J M c hs hv k0 hk0 hc hmin G hE
  let ι := {z : MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p] × (Fin (s + 1) → ℤ) //
    G.IsHW z.2 z.1 ∧ z.1 ∈ Wtot p LL J M (Fin.last s) ∧ z.1 ≠ 0}
  have h1 := GlX.span_hw G hst hS (ι := ι) (fun z => z.1.1) (fun z => z.1.2) (fun z => z.2.1) (fun z => z.2.2.1)
    (fun z => z.2.2.2) (by
      intro μ v hvW hvh
      by_cases hv0 : v = 0
      · rw [hv0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨(v, μ), hvh, hvW, hv0⟩, rfl⟩)
  refine h1.trans (iSup_le fun z => le_iSup_of_le z.1.2 ?_)
  refine G.gS_le ?_ (G.gS_stable _)
  intro v hv'
  rw [Set.mem_singleton_iff] at hv'
  rw [hv']
  exact G.subset_gS _ ⟨z.2.1, z.2.2.1⟩
end Formalism.InvariantFactorPaths.L4
