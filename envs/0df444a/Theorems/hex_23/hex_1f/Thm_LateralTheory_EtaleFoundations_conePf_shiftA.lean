-- Prove2me | Theorems.hex_23.hex_1f.Thm_LateralTheory_EtaleFoundations_conePf_shiftA
-- name    : LateralTheory.EtaleFoundations.conePf.shiftA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:07.640797+00:00
-- url     : https://prove2.me/theorems/231ff615-c368-52ce-be71-a21a3303d011
-- title:
--   cone Pf: shift A
-- statement:
--   The cone Pf construction uses the shift A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L155-L160

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')

theorem LateralTheory.EtaleFoundations.conePf.shiftA (U : Scheme.{0}) (q1 q2 w : ℤ) (hq : q1 + q2 = w + 1) (k : ℤ) (hk : k = q1) (h1 : k + q2 = w + 1)
    (h2 : q1 - 1 + 1 = k) (h3 : q1 + -1 = q1 - 1) (a : Sec (I.X q1) U) (b : Sec (J.X q2) U) :
    τ.mul U k q2 (w + 1) h1 (Sec.map ((mappingCone.fst f).1.v (q1 - 1) k h2) (Sec.map ((mappingCone.inl f).v q1 (q1 - 1) h3) a)) b =
      τ.mul U q1 q2 (w + 1) hq a b := by sorry
