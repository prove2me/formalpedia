-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.uFin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:13:32.910556+00:00
-- url     : https://prove2.me/submissions/be177ea0-a4f6-4715-8000-ca685d253906

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_9f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveraginStatement
import Definitions.hex_d2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompactStatement
import Definitions.hex_38.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimStablePolyAveragesWeightsStatement
import Definitions.hex_cd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmooth
import Theorems.hex_86.hex_52.Thm_GlobalTheory_PsCo_Pc3_fock_reproducing_formula
import Theorems.hex_a0.hex_83.Thm_GlobalTheory_PsCo_PcEF_UF_irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages
import Theorems.hex_02.hex_f7.Thm_GlobalTheory_PsCo_PcEF_UF_unitaryRep_upq_matrixFunction
import Theorems.hex_df.hex_00.Thm_GlobalTheory_PsCo_PcEF_finDimStable_isSumOfKTypes
import Theorems.hex_44.hex_98.Thm_GlobalTheory_PsCo_PolyAvg_polyAvg
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped InnerProductSpace
private theorem matrixExpAt {n : ℕ} (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (h : inG ε X) :
    toM (expG ε X t) = NormedSpace.exp ((t : ℂ) • X) := by
  rw [expG, dif_pos h]
  exact IsUnit.unit_spec _
private theorem finiteFromAveraging : Repro → GlobalTheory.PsCo.PcEF.UF.PolyAvgP → UFin := by
  intro hR hPA n ε U _ _ _ π hπ hirr d
  obtain ⟨σ, hσ, hσirr, hσπ⟩ := GlobalTheory.PsCo.PcEF.UF.unitaryRep_upq_matrixFunction n ε U π hπ hirr
  obtain ⟨L, hLf, hL⟩ := GlobalTheory.PsCo.PcEF.UF.irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages GlobalTheory.PsCo.PcEF.finDimStable_isSumOfKTypes
    hPA n ε U σ hσ hσirr d
  obtain ⟨Q, hQd, hQ⟩ := hR n ε d
  have := hLf
  refine ⟨L.map (ReciprocityTheory.ChartRestriction.DS.smD ε σ).subtype, inferInstance, fun v hv => ?_, fun v hv Z hZ => ?_⟩
  · have hint : Integrable (fun k : KG ε => ev (toMK k) Q • σ (toMK k) v) (muK ε) := by
      have hc : Continuous (fun k : KG ε => ev (toMK k) Q • σ (toMK k) v) := by
        refine Continuous.smul ?_ ?_
        · exact (MvPolynomial.continuous_eval Q).comp (continuous_pi fun i => by
            rcases i with x | x
            · exact (continuous_apply x.2).comp ((continuous_apply x.1).comp (by fun_prop))
            · exact continuous_star.comp ((continuous_apply x.2).comp ((continuous_apply x.1).comp (by fun_prop))))
        · have : (fun k : KG ε => σ (toMK k) v) = fun k : KG ε => π (k : UJ ε) v := funext fun k => by
            rw [← hσπ]
          rw [this]
          exact (hπ.continuous_apply v).comp continuous_subtype_val
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have key : ∫ k : KG ε, ev (toMK k) Q • σ (toMK k) v ∂(muK ε) = v := by
      refine ext_inner_left ℂ fun l => ?_
      rw [← integral_inner hint]
      obtain ⟨P, hPd, hP⟩ := hv l
      have e1 : ∀ k : KG ε, ⟪l, ev (toMK k) Q • σ (toMK k) v⟫_ℂ = ev (toMK k) Q * ev (toMK k) P := by
        intro k
        rw [inner_smul_right, show σ (toMK k) = π (k : UJ ε) from hσπ _, hP]
      simp_rw [e1]
      rw [← hQ P hPd]
      have h1 := hP 1
      simp only [map_one, OneMemClass.coe_one] at h1
      change ev (toMK (1 : KG ε)) P = _
      rw [← h1]
      rfl
    rw [← key]
    exact hL Q hQd v
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    have hD := (ReciprocityTheory.ChartRestriction.DS.isDerivedOn_smE hσ).deriv Z hZ w
    refine ⟨_, hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)⟩
    simp only [Submodule.coe_subtype]
    rw [← hσπ, matrixExpAt ε Z t hZ]


theorem solution : UFin := by
  exact finiteFromAveraging GlobalTheory.PsCo.Pc3.fock_reproducing_formula GlobalTheory.PsCo.PolyAvg.polyAvg
