-- Prove2me | solution 2 for GroundTheory.ProfCoh.cochainOf_normHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:14:36.439463+00:00
-- url     : https://prove2.me/submissions/81a53838-e822-4e10-99c6-eac2abd6e0f6

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_cd.hex_73.Def_GroundTheory_ProfiniteCohomology_RealPlaces_NormHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k F : Type u} [CommRing k] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Fintype F] {X Y Z : Rep.{u} k F} [IsDiscreteRep X] [IsDiscreteRep Y] [IsDiscreteRep Z]
  (μ : X ⊗ Y ⟶ Z)
omit [IsDiscreteRep X]
theorem solution {s m : ℕ} (h : s = m + 1) (e : X) (y : (cochainsComplex Y).X s) :
    cochainOf Z (normHomotopy μ h e y) = normHomotopyFun μ h e (cochainOf Y y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
