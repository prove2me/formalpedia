-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.sumS_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:59.449176+00:00
-- url     : https://prove2.me/submissions/5120403c-a6b1-4c77-9c57-5c61f3a1f528

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
omit [StarRing K]
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (A : Fin r → FractionalIdeal (𝓞 K)⁰ K) (e : Fin r → V) : (sumS A e).FG := by
  have : sumS A e ≤ ⨆ a, (A a).coeToSubmodule.map ((LinearMap.toSpanSingleton K V (e a)).restrictScalars (𝓞 K)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, x, hx, rfl⟩
    exact Submodule.mem_iSup_of_mem a ⟨x, hx, rfl⟩
  exact (Submodule.fg_iSup _ fun a => ((A a).fg_of_isNoetherianRing le_rfl).map _).of_le this
end GlobalTheory.LoopC.RowGlue
