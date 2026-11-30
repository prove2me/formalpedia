-- Prove2me | Theorems.hex_48.hex_7e.Thm_LateralTheory_EtaleFoundations_conePf_decomp
-- name    : LateralTheory.EtaleFoundations.conePf.decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:08.129754+00:00
-- url     : https://prove2.me/theorems/487e3a63-b260-5bf2-af56-029967dea2b9
-- title:
--   cone Pf: decomp
-- statement:
--   The cone Pf construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L208-L219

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

theorem LateralTheory.EtaleFoundations.conePf.decomp (U : Scheme.{0}) (w : ℤ) :
    (Q1 (J := J) f U w).comp (P1 f U w) + (Q2 (J := J) f U w).comp (P2 f U w) = LinearMap.id := by sorry
