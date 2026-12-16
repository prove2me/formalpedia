-- Prove2me | solution 1 for GlobalTheory.CuspOrth.ip_rt_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:03:00.171313+00:00
-- url     : https://prove2.me/submissions/dc34e59f-caeb-4813-a36c-aedf3961ffe0

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Theorems.hex_94.hex_6c.Thm_GlobalTheory_CuspOrth_ip_rt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson GlobalTheory.Published Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CuspOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω : HChar E}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure]
namespace GlobalTheory.CuspOrth
theorem _root_.solution (hω : ω.IsUnitary) {D : Submodule ℂ (Sm E a)} (hD : D ≤ bddSm ω) {g : GA E a}
    (hg : ∀ x ∈ D, rt E a g⁻¹ x ∈ D) {ψ p : Sm E a} (hψ : ψ ∈ bddSm ω) (hp : p ∈ D)
    (e : ∀ x ∈ D, ip μ x ψ = ip μ x p) : ∀ x ∈ D, ip μ x (rt E a g ψ) = ip μ x (rt E a g p) := fun x hx => by
  rw [ip_rt μ hω (hD hx) hψ, ip_rt μ hω (hD hx) (hD hp), e _ (hg x hx)]
end GlobalTheory.CuspOrth
