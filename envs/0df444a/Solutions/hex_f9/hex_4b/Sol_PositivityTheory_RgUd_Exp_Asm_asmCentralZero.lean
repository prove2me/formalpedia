-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Asm.asmCentralZero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:41.099581+00:00
-- url     : https://prove2.me/submissions/e098f2ae-87bf-4a2f-a585-f1bf6e141b2a

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_b1.hex_91.Thm_PositivityTheory_RgUd_Exp_Asm_asmScalar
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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : ℕ} (hn : n = 0) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) k) V) : HasCentralChar ρ 1 := by
  exact fun z v => by
    rw [asmScalar hn z, map_one]
    simp
