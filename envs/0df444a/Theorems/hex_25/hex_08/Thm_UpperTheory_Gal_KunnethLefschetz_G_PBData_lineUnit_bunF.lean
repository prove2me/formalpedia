-- Prove2me | Theorems.hex_25.hex_08.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_lineUnit_bunF
-- name    : UpperTheory.Gal.KunnethLefschetz.G.PBData.lineUnit_bunF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:45:48.839428+00:00
-- url     : https://prove2.me/theorems/2508143b-06d8-569a-88e9-e840e9cf7249
-- title:
--   PBData: line Unit bun F
-- statement:
--   The PBData construction uses the line Unit bun F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L408-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/LineUnitBunF.lean#L408-L419

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
open UpperTheory.Gal.KunnethLefschetz.G.PBData
variable {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d)

theorem UpperTheory.Gal.KunnethLefschetz.G.PBData.lineUnit_bunF {V : Scheme.{0}} (x : V ⟶ T) (a : Fin 2 → (V ⟶ P.T')) (h : ∀ s, a s ≫ P.e = x) :
    lineUnit (P.bunF ≫ pullback.snd P.bunV (PGL.pr d) ≫ PGL.line d) (cechPt P.e 1 x a h) =
      P.w (a 0) (a 1) ((h 0).trans (h 1).symm) := by sorry
