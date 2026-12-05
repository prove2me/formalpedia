-- Prove2me | solution 1 for GlobalTheory.TwU.KerMove.twO_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:30.697572+00:00
-- url     : https://prove2.me/submissions/6bb04d94-250a-45ca-8833-0d7ff6be0a05

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_83.hex_c3.Thm_P2M_GlobalTheory_TwU_KerMove_localization_map__6332075e6ffd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
variable {W : Type} [AddCommGroup W] [Module D.host.E W] [Module (𝓞 D.host.E) W] [IsScalarTower (𝓞 D.host.E) D.host.E W]
  (f : W →ₗ[D.host.E] W)
theorem solution (M M' : Submodule (𝓞 D.host.E) W) (hM : ∀ x ∈ M, f x ∈ M') (c : ℕ) (ex : HeightOneSpectrum (𝓞 D.host.E) → ℤ) (x : W)
    (hx : x ∈ twist₂ M c ex) : f x ∈ twist₂ M' c ex := by
  rw [mem_twO] at hx ⊢
  intro Q
  rw [← map_smul]
  exact localization_map₂ f M M' hM Q _ (hx Q)
