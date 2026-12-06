-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.expBound_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:22.540389+00:00
-- url     : https://prove2.me/submissions/c59a7be9-d76b-4514-bd2e-3fb081455889

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_33.hex_4a.Thm_GlobalTheory_LocGL_UnitaryOrder_norm_eq_one_of_isUnitarisable
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_LocGL_hasCentralChar_of_equiv
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_f9.hex_4b.Thm_PositivityTheory_RgUd_Exp_Asm_asmCentralZero
import Theorems.hex_9d.hex_10.Thm_PositivityTheory_RgUd_Exp_Asm_asmGeneric
import Theorems.hex_b5.hex_55.Thm_PositivityTheory_RgUd_Exp_Asm_asmLower
import Theorems.hex_62.hex_66.Thm_PositivityTheory_RgUd_Exp_Asm_asmUpper
import Theorems.hex_70.hex_e0.Thm_PositivityTheory_RgUd_Exp_Asm_asmZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp
open PositivityTheory.RgUd.Exp.Asm
theorem solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    MoveLast k → MoveFirst k → ThetaProd k → ThetaFacts k → CentralProd2 k → ExpLow k → ExpBound k := by
  intro hML hMF hT hF hC hL
  unfold ExpBound
  intro h N x hd hirr hU hG j ω s hm hω hn
  obtain ⟨y, hd2, ⟨E⟩⟩ := hML h N x hd hirr j
  have hy2 : y.1 + (x j).1 = N := (Fin.sum_univ_two _).symm.trans hd2
  rcases Nat.eq_zero_or_pos y.1 with hy0 | hy0
  · have hcy : HasCentralChar y.rep 1 := asmCentralZero hy0 y.rep
    have hcπ : HasCentralChar (prodIrr ![y, x j] hd2) (1 * ω) := hC y (x j) N hd2 1 ω hcy hω
    have hcπ' : HasCentralChar (prodIrr x hd) (1 * ω) := hasCentralChar_of_equiv E.symm hcπ
    have := Model.nontrivial_of_isIrreducible hirr
    have h1 : ∀ z, ‖(((1 * ω) z : ℂˣ) : ℂ)‖ = 1 := fun z =>
      GlobalTheory.LocGL.UnitaryOrder.norm_eq_one_of_isUnitarisable hU (hcπ' z)
    have hs : s = 0 := asmZero ω (x j).1 hm s hn (fun z => by simpa using h1 z)
    rw [hs, abs_zero]
    norm_num
  · have hlow := asmLower hL y (x j) hd2 (asmGeneric hG E)
      (GlobalTheory.GenericUnitary.isUnitarisable_of_equiv E hU) hy0 ω s hm hω hn
    obtain ⟨y', hd3, ⟨E'⟩⟩ := hMF h N x hd hirr j
    have hy3 : (x j).1 + y'.1 = N := (Fin.sum_univ_two _).symm.trans hd3
    have hy' : 1 ≤ y'.1 := by omega
    have hup := asmUpper hL hT hF (x j) y' hd3 (asmGeneric hG E')
      (GlobalTheory.GenericUnitary.isUnitarisable_of_equiv E' hU) hy' ω s hm hω hn
    rw [abs_lt]
    constructor <;> linarith
