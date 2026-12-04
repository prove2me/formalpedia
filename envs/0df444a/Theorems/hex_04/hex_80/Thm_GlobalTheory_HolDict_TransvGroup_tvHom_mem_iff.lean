-- Prove2me | Theorems.hex_04.hex_80.Thm_GlobalTheory_HolDict_TransvGroup_tvHom_mem_iff
-- name    : GlobalTheory.HolDict.TransvGroup.tvHom_mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:20.243038+00:00
-- url     : https://prove2.me/theorems/04807916-5fb4-5054-bbd9-46763ae21178
-- title:
--   Transv Group: tv Hom mem iff
-- statement:
--   The Transv Group construction uses the tv Hom mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicTransvectionSubgroupEqAdelesClosed.lean#L162-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicTransvectionSubgroupEqAdelesClosed.lean#L162-L190

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J N : Matrix (Fin n) (Fin n) E} {δ : E}

theorem GlobalTheory.HolDict.TransvGroup.tvHom_mem_iff (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (hδ : σ δ = -δ)
    {c : E →ₗ[F] F} (hc : c δ = 1) {i j : Fin n} (hij : N i j ≠ 0) (s : Multiplicative R) :
    tvHom R σ hN hJ hδ s ∈ HFinIn R σ J ↔ s.toAdd ∈ Set.range (algebraMap F R) := by sorry
