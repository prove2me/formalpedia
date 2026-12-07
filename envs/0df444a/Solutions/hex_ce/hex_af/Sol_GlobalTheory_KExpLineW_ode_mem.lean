-- Prove2me | solution 1 for GlobalTheory.KExpLineW.ode_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:12.982848+00:00
-- url     : https://prove2.me/submissions/c3aaa7a1-5fd8-4c53-8b31-a76bdf647f19

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPairStatement
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperatorStatement
import Definitions.hex_c9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactArchOperatorPreservesFockVacuaStatement
import Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIntertwinesFockDerivatiStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairCompactLineAction
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KExpLineW
variable {α : Type}
namespace GlobalTheory.KExpLineW
theorem _root_.solution {ι : Type} [Fintype ι] (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (Z : Submodule ℂ (ι → ℂ))
    (hA : ∀ z ∈ Z, A z ∈ Z) (y : ℝ → ι → ℂ) (hy : ∀ t, HasDerivAt y (A (y t)) t) (h0 : y 0 ∈ Z) (t : ℝ) :
    y t ∈ Z := by
  obtain ⟨Z', hc⟩ := Submodule.exists_isCompl Z
  let q : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Z'.projection Z hc.symm
  have hq0 : ∀ z, q z = 0 ↔ z ∈ Z := fun z => Submodule.projection_apply_eq_zero_iff hc.symm
  have hqq : ∀ z, q (q z) = q z := fun z =>
    Submodule.projection_apply_of_mem_left hc.symm (Submodule.projection_apply_mem hc.symm z)
  have hkill : ∀ z, q (A z) = q (A (q z)) := by
    intro z
    have hz : z - q z ∈ Z := (hq0 _).1 (by rw [map_sub, hqq, sub_self])
    have h2 := (hq0 _).2 (hA _ hz)
    rw [map_sub, map_sub, sub_eq_zero] at h2
    exact h2
  let Bc : (ι → ℂ) →L[ℝ] (ι → ℂ) := ((q ∘ₗ A).restrictScalars ℝ).toContinuousLinearMap
  let qc : (ι → ℂ) →L[ℝ] (ι → ℂ) := (q.restrictScalars ℝ).toContinuousLinearMap
  have hu : ∀ t, HasDerivAt (fun s => q (y s)) (Bc (q (y t))) t := by
    intro t
    have h := qc.hasFDerivAt.comp_hasDerivAt t (hy t)
    have e : Bc (q (y t)) = qc (A (y t)) := (hkill (y t)).symm
    rw [e]
    exact h
  have hv : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ι → ℂ)) (Bc 0) t := by
    intro t
    rw [map_zero]
    exact hasDerivAt_const t 0
  have heq := ODE_solution_unique_univ (v := fun _ => Bc) (s := fun _ => Set.univ) (K := ‖Bc‖₊) (t₀ := 0)
    (fun _ => Bc.lipschitz.lipschitzOnWith) (fun t => ⟨hu t, trivial⟩) (fun t => ⟨hv t, trivial⟩)
    ((hq0 _).2 h0)
  exact (hq0 _).1 (congrFun heq t)
end GlobalTheory.KExpLineW
