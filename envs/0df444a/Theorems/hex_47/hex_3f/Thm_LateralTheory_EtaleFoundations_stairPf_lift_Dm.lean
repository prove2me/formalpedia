-- Prove2me | Theorems.hex_47.hex_3f.Thm_LateralTheory_EtaleFoundations_stairPf_lift_Dm
-- name    : LateralTheory.EtaleFoundations.stairPf.lift_Dm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:06.138432+00:00
-- url     : https://prove2.me/theorems/473fd1ff-fadb-50ec-aa72-747639c1b3e6
-- title:
--   stair Pf: lift Dm
-- statement:
--   The stair Pf construction uses the lift Dm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L91-L101

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]
variable {C J T : Cx R}

theorem LateralTheory.EtaleFoundations.stairPf.lift_Dm (τ : Pair C J T) (U : Scheme.{0}) (w : ℤ) (x : Tens C J U w) :
    τ.lift U (w + 1) (Dm U w (w + 1) rfl x) = Sec.map (T.d w (w + 1)) (τ.lift U w x) := by sorry
