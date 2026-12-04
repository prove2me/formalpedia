-- Prove2me | solution 1 for GlobalTheory.LoopC.GlueCount.smul_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:48.371496+00:00
-- url     : https://prove2.me/submissions/d7ab4c34-3d05-43ef-854f-a1b3e3d5301d

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]
omit [NumberField K] [StarRing K] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [AddCommGroup W] [Module K W]
namespace GlobalTheory.LoopC.GlueCount
theorem _root_.solution {M : Submodule (𝓞 K) V} (s : 𝓞 K) {x : V} (hx : x ∈ M) : (s : K) • x ∈ M := by
  have := M.smul_mem s hx
  rwa [← algebraMap_smul K s] at this
end GlobalTheory.LoopC.GlueCount
