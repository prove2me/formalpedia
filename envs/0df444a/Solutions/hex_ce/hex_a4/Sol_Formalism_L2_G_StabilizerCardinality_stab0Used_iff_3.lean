-- Prove2me | solution 3 for Formalism.L2.G.StabilizerCardinality.stab0Used_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:09.31748+00:00
-- url     : https://prove2.me/submissions/a76baf69-6a46-4807-a91e-d1f50567f14d

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) : Stab0Used D ↔ Formalism.MainNotions.OrbitPlaces.Stab0 D := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Stab0Used; try unfold Formalism.MainNotions.OrbitPlaces.Stab0; first | tauto | simp_all | grind | aesop)
