-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.trPair_lin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:54.465138+00:00
-- url     : https://prove2.me/submissions/f2c38fcc-5e20-4a28-b615-4c14f3ae12bf

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_85.hex_49.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_eq
import Theorems.hex_8b.hex_38.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trace_cs
import Theorems.hex_b0.hex_ed.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trace_sigR
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
private theorem portHelper1855c10f26f5 {n : ℕ} (b : HermR (Fv F v) σ n) : cs σ (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = b := by
  ext i j; exact b.2 i j
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end


section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
private theorem portHelper07aac29a71ca {p q r : ℕ} (x : Matrix (Fin p) (Fin q) (Fv F v ⊗[F] E)) (y : Matrix (Fin q) (Fin r) (Fv F v ⊗[F] E)) :
    cs σ (x * y) = cs σ y * cs σ x := by
  ext i j; simp [cs, Matrix.mul_apply, mul_comm]
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}

theorem solution (hcm : IsCMExt F E σ) {n : ℕ} (T b : HermR (Fv F v) σ n) (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    trPair (Fv F v) T.1 (cs σ x * b.1 + b.1 * x) =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T.1 * b.1 * x)) := by
  have h1 : Matrix.trace (T.1 * (cs σ x * b.1)) = sigR (Fv F v) σ (Matrix.trace (T.1 * b.1 * x)) := by
    rw [← trace_cs, PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.portHelper07aac29a71ca, PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.portHelper07aac29a71ca, PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.portHelper1855c10f26f5, PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.portHelper1855c10f26f5, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [trPair_eq, Matrix.mul_add, Matrix.trace_add, map_add, h1, trace_sigR hcm, ← Matrix.mul_assoc, ← two_mul,
    ← mul_assoc]
  have : algebraMap F (Fv F v) (1 / 2) * 2 = 1 := by
    rw [show (2 : Fv F v) = algebraMap F (Fv F v) 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
  rw [this, one_mul]
