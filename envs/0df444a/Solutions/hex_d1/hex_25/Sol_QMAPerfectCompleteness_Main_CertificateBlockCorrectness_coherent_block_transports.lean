-- Prove2me | solution 1 for QMAPerfectCompleteness.Main.CertificateBlockCorrectness.coherent_block_transports
-- status  : ACCEPTED   (prove)
-- author  : @Dorian Rudolph
-- created : 2026-11-14T17:08:51.188888+00:00
-- url     : https://prove2.me/submissions/a7d31615-a45d-479b-b16b-6c165576ee1d

/- Generated from Solutions.CertificateBlockCompilerCorrectness by authoritative Stage-2 skeleton subtraction.
Original explanatory text, declaration names and scoped commands are retained.
Only selected proof cuts, import rewrites and fact-indexed platform edits are applied. -/
import Definitions.hex_20.hex_fe.Def_QMAPerfectCompleteness_Main_Compiler
import Definitions.hex_21.hex_50.Def_QMAPerfectCompleteness_Main_Cyclic
import Init.Data.BitVec.Bitblast
import Definitions.hex_7f.hex_70.Def_QMAPerfectCompleteness_Main_BlockEncoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_d6.hex_39.Def_QMAPerfectCompleteness_Proof_BlockClockCoordinates
import Definitions.hex_5e.hex_f2.Def_QMAPerfectCompleteness_Proof_BlockCompiler
import Definitions.hex_e4.hex_e8.Def_QMAPerfectCompleteness_Proof_BlockCoordinates
import Definitions.hex_41.hex_22.Def_QMAPerfectCompleteness_Proof_BlockEncoding
import Definitions.hex_e5.hex_8e.Def_QMAPerfectCompleteness_Proof_BlockImplements
import Definitions.hex_9d.hex_a6.Def_QMAPerfectCompleteness_Proof_BlockLogicalActions
import Definitions.hex_8d.hex_19.Def_QMAPerfectCompleteness_Proof_BlockLogicalSelect
import Definitions.hex_77.hex_ee.Def_QMAPerfectCompleteness_Proof_BlockProgramPlacement
import Definitions.hex_87.hex_b7.Def_QMAPerfectCompleteness_Proof_BlockStateCoordinates
import Definitions.hex_cb.hex_c9.Def_QMAPerfectCompleteness_Proof_BlockTaggedActions
import Definitions.hex_ac.hex_e6.Def_QMAPerfectCompleteness_Proof_BlockVerifierCoordinates
import Definitions.hex_5a.hex_98.Def_QMAPerfectCompleteness_Proof_BooleanCircuits
import Definitions.hex_ce.hex_58.Def_QMAPerfectCompleteness_Proof_CertificateBlockCompilerCorrectness
import Definitions.hex_6c.hex_c6.Def_QMAPerfectCompleteness_Proof_CertificateBlockCorrectness
import Definitions.hex_e7.hex_74.Def_QMAPerfectCompleteness_Proof_CertificateClosingActions
import Definitions.hex_19.hex_4b.Def_QMAPerfectCompleteness_Proof_CertificateClosingCircuit
import Definitions.hex_d6.hex_cf.Def_QMAPerfectCompleteness_Proof_CertificateCoordinates
import Definitions.hex_06.hex_1d.Def_QMAPerfectCompleteness_Proof_CertificateHadamardCoordinates
import Definitions.hex_59.hex_44.Def_QMAPerfectCompleteness_Proof_CertificateHistoryCoordinates
import Definitions.hex_3f.hex_22.Def_QMAPerfectCompleteness_Proof_CertificateHistoryPrograms
import Definitions.hex_bc.hex_b3.Def_QMAPerfectCompleteness_Proof_CertificateLogicalSelect
import Definitions.hex_1f.hex_32.Def_QMAPerfectCompleteness_Proof_CertificateMasterHistory
import Definitions.hex_5a.hex_79.Def_QMAPerfectCompleteness_Proof_CertificateMasterLayout
import Definitions.hex_8d.hex_50.Def_QMAPerfectCompleteness_Proof_CertificateMixture
import Definitions.hex_25.hex_35.Def_QMAPerfectCompleteness_Proof_CertificateOldPrograms
import Definitions.hex_8e.hex_c1.Def_QMAPerfectCompleteness_Proof_CertificatePostCorrectness
import Definitions.hex_d2.hex_bd.Def_QMAPerfectCompleteness_Proof_CertificateQuantumTransports
import Definitions.hex_d3.hex_8b.Def_QMAPerfectCompleteness_Proof_CertificateRangeCircuit
import Definitions.hex_dc.hex_95.Def_QMAPerfectCompleteness_Proof_CertificateReadout
import Definitions.hex_2f.hex_0c.Def_QMAPerfectCompleteness_Proof_CertificateStageActions
import Definitions.hex_dd.hex_76.Def_QMAPerfectCompleteness_Proof_CertificateValidity
import Definitions.hex_22.hex_af.Def_QMAPerfectCompleteness_Proof_CertificateValidityCircuit
import Definitions.hex_8c.hex_7f.Def_QMAPerfectCompleteness_Proof_CertificateVerifierCoordinates
import Definitions.hex_7b.hex_9b.Def_QMAPerfectCompleteness_Proof_CertificateVerifierLayout
import Definitions.hex_6a.hex_b3.Def_QMAPerfectCompleteness_Proof_CircuitUnitary
import Definitions.hex_73.hex_42.Def_QMAPerfectCompleteness_Proof_ClockCircuits
import Definitions.hex_e2.hex_59.Def_QMAPerfectCompleteness_Proof_CoherentCertificate
import Definitions.hex_18.hex_3b.Def_QMAPerfectCompleteness_Proof_ComparisonCircuits
import Definitions.hex_ca.hex_8f.Def_QMAPerfectCompleteness_Proof_ControlCircuits
import Definitions.hex_28.hex_49.Def_QMAPerfectCompleteness_Proof_Cyclic
import Definitions.hex_56.hex_11.Def_QMAPerfectCompleteness_Proof_Dyadic
import Definitions.hex_e9.hex_8d.Def_QMAPerfectCompleteness_Proof_DynamicBlockCompiler
import Definitions.hex_b9.hex_5f.Def_QMAPerfectCompleteness_Proof_DynamicRangeLayout
import Definitions.hex_ed.hex_77.Def_QMAPerfectCompleteness_Proof_EqualityCircuits
import Definitions.hex_80.hex_3d.Def_QMAPerfectCompleteness_Proof_EuclideanStates
import Definitions.hex_81.hex_c1.Def_QMAPerfectCompleteness_Proof_IndexHadamards
import Definitions.hex_09.hex_a7.Def_QMAPerfectCompleteness_Proof_PointwiseSetup
import Definitions.hex_17.hex_44.Def_QMAPerfectCompleteness_Proof_ReversibleGadgets
import Definitions.hex_eb.hex_45.Def_QMAPerfectCompleteness_Proof_VariableComparison
import Definitions.hex_33.hex_82.Def_QMAPerfectCompleteness_Proof_VariableEquality
import Definitions.hex_21.hex_cd.Def_QMAPerfectCompleteness_Proof_VariableHistoryEquality
import Definitions.hex_bb.hex_c9.Def_QMAPerfectCompleteness_Proof_VerifierAnalysis
import Theorems.hex_6c.hex_f6.Thm_QMAPerfectCompleteness_Main_CertificateBlockCorrectness_hadamard_transports
import Theorems.hex_c8.hex_d9.Thm_QMAPerfectCompleteness_Main_CertificateBlockCorrectness_select_transports

/- Namespace registrations retained from original proof-only imports. -/
namespace QMAPerfectCompleteness.Main.BlockComposition
end QMAPerfectCompleteness.Main.BlockComposition
namespace QMAPerfectCompleteness.Main.BlockTransport
end QMAPerfectCompleteness.Main.BlockTransport
namespace QMAPerfectCompleteness.Main.BlockHistoryCoordinates
end QMAPerfectCompleteness.Main.BlockHistoryCoordinates
namespace QMAPerfectCompleteness.Main.BlockHadamardCoordinates
end QMAPerfectCompleteness.Main.BlockHadamardCoordinates
namespace QMAPerfectCompleteness.Main.Certificate
end QMAPerfectCompleteness.Main.Certificate
namespace QMAPerfectCompleteness.Main.DiagonalProof
end QMAPerfectCompleteness.Main.DiagonalProof
namespace QMAPerfectCompleteness.Main.CoordinateFibers
end QMAPerfectCompleteness.Main.CoordinateFibers

/- Inline helpers retained from Solutions.BlockImplements. -/
section


/-! Exact realization of the literal paper compiler on the published wire layout. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Matrix
open scoped Kronecker
namespace QMAPerfectCompleteness.Main.BlockImplements
open BlockCompiler BlockCoordinates BlockClockCoordinates ReversibleGadgets





theorem transports_mul {α β : Type*} [Fintype α] [Fintype β]
    (e f g : α → β) (C D : Matrix β β ℂ) (U W : Matrix α α ℂ)
    (hC : Transports f g C U) (hD : Transports e f D W) :
    Transports e g (C*D) (U*W) := by
  unfold Transports at *
  rw [Matrix.mul_assoc,hD,← Matrix.mul_assoc,hC,Matrix.mul_assoc]









variable (V : Verifier gatesG2)






































end QMAPerfectCompleteness.Main.BlockImplements

end

/- Inline helpers retained from Solutions.CertificateLogicalSelect. -/
section


/-! Certificate-diagonal logical assembly of the coherent block SELECT. -/
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Kronecker
namespace QMAPerfectCompleteness.Main.CertificateLogicalSelect
open BlockImplements BlockLogicalSelect CertificateMixture
variable (V : Verifier gatesG2)














lemma kronecker_identity_eq_blockDiagonal (M : Matrix (V.BlockReg (indexQubits V)) (V.BlockReg (indexQubits V)) ℂ) :
    M ⊗ₖ (1 : Matrix (Claim V) (Claim V) ℂ) = Matrix.blockDiagonal (fun _ => M) := by
  classical
  ext y x
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.blockDiagonal_apply,mul_ite]





/-- The same literal H banks give the paper block unitary on each certificate branch. -/
theorem full_assembly :
    CertificateHadamardCoordinates.logicalH V (indexHadamard (indexQubits V)) *
      Matrix.blockDiagonal (fun c : Claim V =>
        ∑ j : Fin (2^indexQubits V),Matrix.single j j (1 : ℂ) ⊗ₖ V.branch c.1 c.2.1.val c.2.2.val j.val) *
      CertificateHadamardCoordinates.logicalH V (indexHadamard (indexQubits V)) =
      Matrix.blockDiagonal (fun c : Claim V => V.blockUnitary (indexQubits V) c.1 c.2.1.val c.2.2.val) := by
  have hH : CertificateHadamardCoordinates.logicalH V (indexHadamard (indexQubits V)) =
      Matrix.blockDiagonal (fun _ : Claim V => indexHadamard (indexQubits V) ⊗ₖ (1 : Matrix V.Body V.Body ℂ)) :=
    kronecker_identity_eq_blockDiagonal V _
  simp only [hH,← Matrix.blockDiagonal_mul]
  rfl

end QMAPerfectCompleteness.Main.CertificateLogicalSelect

end



/-! Exact coherent master-layout block circuit, with literal dynamic comparisons. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Matrix
open scoped Kronecker
namespace QMAPerfectCompleteness.Main.CertificateBlockCorrectness
end QMAPerfectCompleteness.Main.CertificateBlockCorrectness
section
open QMAPerfectCompleteness QMAPerfectCompleteness.Main QMAPerfectCompleteness.Main.CertificateBlockCorrectness
open CertificateMasterLayout BlockCompiler BlockImplements
variable (V : Verifier gatesG2)







/-- Literal coherent block correctness on any prepared certificate-dependent workspace.
All certificate coherences are retained and all dynamic branch tags are erased. -/
theorem solution (s : CertificateMixture.Claim V → Basis (work V))
    (hs : Prepared V (certSpace V s)) :
    Transports (embed V (certSpace V s)) (embed V (certSpace V s)) (circuitMatrix (gates V))
      (Matrix.blockDiagonal (fun c : CertificateMixture.Claim V =>
        V.blockUnitary (indexQubits V) c.1 c.2.1.val c.2.2.val)) := by
  let e := embed V (certSpace V s)
  have hH := hadamard_transports V s
  have hS := select_transports V (certSpace V s) hs
  have hSH := transports_mul e e e _ _ _ _ hS hH
  have hHSH := transports_mul e e e _ _ _ _ hH hSH
  have h : Transports e e (circuitMatrix (gates V))
      (CertificateHadamardCoordinates.logicalH V (indexHadamard (indexQubits V)) *
        Matrix.blockDiagonal (fun c : CertificateMixture.Claim V =>
          ∑ j : Fin (2^indexQubits V),Matrix.single j j (1 : ℂ) ⊗ₖ V.branch c.1 c.2.1.val c.2.2.val j.val) *
        CertificateHadamardCoordinates.logicalH V (indexHadamard (indexQubits V))) := by
    simpa only [gates,BlockProof.circuitMatrix_append,Matrix.mul_assoc] using hHSH
  rw [CertificateLogicalSelect.full_assembly] at h
  exact h
