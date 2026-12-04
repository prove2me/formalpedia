-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.nM_rowMix_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:34.596304+00:00
-- url     : https://prove2.me/submissions/699a2c9f-25e7-483f-bde3-1c9f9b901165

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {n M : ℕ} (C1 : ℝ)
    (hmul : ∀ (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (y : Matrix (Fin n) (Fin M) (Fv F v ⊗[F] E)),
      nM v (x * y) ≤ C1 * nM v x * nM v y)
    (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    nM v (rowMix x Y) ≤ C1 * nM v x * nM v Y := by
  have h := hmul x (Matrix.of Y)
  have e : (x * Matrix.of Y : Matrix (Fin n) (Fin M) (Fv F v ⊗[F] E)) = Matrix.of (rowMix x Y) := by
    ext c i
    erw [Matrix.mul_apply]
    rfl
  rw [e] at h
  exact h
end PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
