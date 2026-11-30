-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.exists_of_mem_Lball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:08.68225+00:00
-- url     : https://prove2.me/submissions/9249670a-6e74-46e9-8ef3-01a32c6b7efa

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] instMSpi instBSpi
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution {s : kˣ} {l : Mir k ((i + 1) + t + 1)} (hl : l ∈ Lball k i t s) :
    ∃ (c : Fin (i + 1) → k) (d : Fin (t + 1) → k), Multiplicative.ofAdd c ∈ polyBall (i + 1) s ∧
      Multiplicative.ofAdd d ∈ polyBall (t + 1) s ∧ l = uEl k i t c d := by
  obtain ⟨v, hv, rfl⟩ := hl
  let w' : Fin ((i + 1) + (t + 1)) → k := v.toAdd
  have e : Fin.append (fun a => w' (Fin.castAdd (t + 1) a)) (fun a => w' (Fin.natAdd (i + 1) a)) = w' :=
    Fin.append_castAdd_natAdd
  refine ⟨fun a => w' (Fin.castAdd (t + 1) a), fun a => w' (Fin.natAdd (i + 1) a), fun a => hv _, fun a => hv _, ?_⟩
  apply Subtype.ext
  show unip k ((i + 1) + t + 1) v = unip k ((i + 1) + (t + 1)) _
  congr 1
  exact congrArg Multiplicative.ofAdd e.symm
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
