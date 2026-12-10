-- Prove2me | solution 1 for GlobalTheory.CapKilled.finite_of_finiteness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:06.874739+00:00
-- url     : https://prove2.me/submissions/4e5570ba-093e-42c9-85ce-aaca713f1c80

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothinStatement
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameInvariantKilledSmoothSpaceCentreMemStatement
import Definitions.hex_6e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodesStatement
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFinitenStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliKilledSlowlyIncreasingSmoothingMemStatement
import Definitions.hex_aa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPo
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_CapKilled_mem_killed
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_CuspMult_mem_killed
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_T_capelliDet_eq_linearCombination_nat_nodes
import Theorems.hex_47.hex_ab.Thm_GlobalTheory_T_capelliKilled_slowlyIncreasing_smoothing_mem
import Theorems.hex_f6.hex_bb.Thm_GlobalTheory_T_exists_conjInvariant_approxIdentity_realLieSmoothing
import Theorems.hex_b9.hex_35.Thm_GlobalTheory_T_tameInvariantKilledSmoothSpace_centre_mem
import Theorems.hex_7d.hex_17.Thm_GlobalTheory_T_tameKilledCapelliSpace_finiteDimensional_of_finiteness


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth Filter Topology
namespace GlobalTheory.CapKilled
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ),
    (∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ),
      FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite → ∀ N : ℕ,
        FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E b L W X N))) →
    ∀ (L : Subgroup (GL (Fin b) (Af E))), IsOpen (L : Set (GL (Fin b) (Af E))) → ∀ W : Submodule ℂ (Kinf E b → ℂ),
      FiniteDimensional ℂ W → ∀ q : (E →+* ℂ) → ℂ → Polynomial ℂ, (∀ τ u, q τ u ≠ 0) →
      ∃ V : Submodule ℂ (Sm E b), FiniteDimensional ℂ V ∧ ∀ ψ : Sm E b, (∀ γ g, ψ.1 (ratGL E b γ * g) = ψ.1 g) →
        (∀ k ∈ L, finRep E b k ψ = ψ) → (∀ g : GA E b, (fun k : Kinf E b => (cptRep E b k ψ).1 g) ∈ W) →
        (∀ g, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖ψ.1 (g * infGL E b y)‖ ≤ C * height y ^ N) →
        (∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0) → ψ ∈ V := by
  intro E _ _ _ b hP L hL W hW q hq
  have hfin : FiniteDimensional ℂ (GlobalTheory.CapKilled.space E b L W q) :=
    GlobalTheory.T.tameKilledCapelliSpace_finiteDimensional_of_finiteness E b hP (GlobalTheory.T.capelliDet_eq_linearCombination_nat_nodes E b) L hL W hW q hq (GlobalTheory.T.tameInvariantKilledSmoothSpace_centre_mem E b L W hW q)
  refine ⟨GlobalTheory.CapKilled.space E b L W q, hfin, fun ψ h1 h2 h3 h4 h5 => ?_⟩
  let ν : Measure (Lie E b) := Measure.addHaar
  obtain ⟨α, hα, hlim⟩ := GlobalTheory.T.exists_conjInvariant_approxIdentity_realLieSmoothing E b ν
  let V' : Submodule ℂ (GA E b → ℂ) := (GlobalTheory.CapKilled.space E b L W q).map (Sm E b).subtype
  have hc : IsClosed (V' : Set (GA E b → ℂ)) := Submodule.closed_of_finiteDimensional V'
  have hM : ψ ∈ leftInv E b ⊓ fixL E b L ⊓ GlobalTheory.CapKilled.ktype E b W ⊓ GlobalTheory.CapKilled.killed E b q :=
    ⟨⟨⟨h1, h2⟩, h3⟩, GlobalTheory.CapKilled.mem_killed.2 h5⟩
  have hmem : ∀ n, smoothing ν (α n) ψ.1 ∈ V' := fun n => by
    obtain ⟨h, hv⟩ := GlobalTheory.T.capelliKilled_slowlyIncreasing_smoothing_mem E b ν (α n) (hα n).1 (hα n).2 L W hW q ψ hM h4
    exact ⟨_, hv, rfl⟩
  have hψ : ψ.1 ∈ V' :=
    hc.mem_of_tendsto (tendsto_pi_nhds.2 fun g => hlim ψ.1 ψ.2 g) (Eventually.of_forall hmem)
  obtain ⟨χ, hχ, e⟩ := hψ
  have e' : χ = ψ := Subtype.ext e
  exact e' ▸ hχ
end GlobalTheory.CapKilled
