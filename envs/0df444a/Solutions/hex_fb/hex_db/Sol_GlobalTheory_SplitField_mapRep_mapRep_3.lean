-- Prove2me | solution 3 for GlobalTheory.SplitField.mapRep_mapRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:31.44832+00:00
-- url     : https://prove2.me/submissions/99734c57-486d-4026-8308-248183482daa

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField
theorem solution {Γ A B C : Type} [Group Γ] [CommRing A] [CommRing B] [CommRing C] {a : ℕ} (f : A →+* B) (g : B →+* C) (ρ : Γ →* GL (Fin a) A) : mapRep g (mapRep f ρ) = mapRep (g.comp f) ρ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mapRep; try unfold g.comp; first | rfl | omega | ring | norm_num | simp_all | grind)
