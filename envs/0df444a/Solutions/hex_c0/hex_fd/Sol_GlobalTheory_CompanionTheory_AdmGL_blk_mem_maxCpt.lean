-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmGL.blk_mem_maxCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:33.615335+00:00
-- url     : https://prove2.me/submissions/cc0eea68-a604-4f03-b377-5e9eee23e523

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
import Definitions.hex_7c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitaryIrreducibleRep
import Definitions.hex_2a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaOfLinearReductive
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalIsoPartOfSimple
import Definitions.hex_b4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFinite
import Theorems.hex_68.hex_79.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_coe_mem
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_90.hex_c8.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_conjTranspose
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_mul
import Theorems.hex_38.hex_21.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_conjTranspose
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_mul
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_one



set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.AdmGL
theorem _root_.solution (e : Fin a × ι ≃ Fin n) (k : Matrix.unitaryGroup (Fin a) (ι → ℂ)) :
    blk e k.1 ∈ GlobalTheory.LinRed.maxCpt (blkG e) := by
  refine ⟨blk_coe_mem e (Unitary.toUnits k), ?_⟩
  rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← blk_conjTranspose, ← blk_mul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).1 k.2, blk_one]
end GlobalTheory.CompanionTheory.AdmGL
