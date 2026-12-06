-- Prove2me | solution 1 for GlobalTheory.T.sum_smul_differential_mem_eigenLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:23.757489+00:00
-- url     : https://prove2.me/submissions/7ec1fd56-0811-4f00-a5b1-fc9e6b483ef3

import Mathlib
import Definitions.hex_99.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSmulDifferentialMemEigenLattice
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_42.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSmulDifferentialMemEigenLatticeStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_3c.hex_1d.Thm_GlobalTheory_FlatCM_HomLat_sum_smul_diff_mem_eigLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0), ∀ (FP : GlobalTheory.CM.GenFib (X.A true).pol) (FB : GlobalTheory.CM.GenFib X.B.pol)
        (MP : Fin p → ((Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))),
        (∀ a, FP.IsDiffOf FB (GlobalTheory.FlatCM.phiP X a) (MP a)) →
        ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ → ∀ τE : E →+* K, (∀ x : 𝓞 E, τE x = ((τ x : 𝓞 K) : K)) →
          ∀ c ∈ GlobalTheory.FlatCM.HomLat.coords X, ∀ e ∈ FP.eigLat (X.A true).t.act τ,
            ∑ a, τE (c a) • MP a e ∈ FB.eigLat X.B.t.act τ := by
  first | exact @GlobalTheory.FlatCM.HomLat.sum_smul_diff_mem_eigLat | exact GlobalTheory.FlatCM.HomLat.sum_smul_diff_mem_eigLat | (intros; apply GlobalTheory.FlatCM.HomLat.sum_smul_diff_mem_eigLat <;> assumption)
end _root_.GlobalTheory.T
