-- Prove2me | Theorems.hex_3d.hex_89.Thm_LateralTheory_EtaleFoundations_conePf_isTensor
-- name    : LateralTheory.EtaleFoundations.conePf.isTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:03.575201+00:00
-- url     : https://prove2.me/theorems/3d893f09-5ba7-5e41-bffe-09d2a32cb93a
-- title:
--   cone Pf: is Tensor
-- statement:
--   The cone Pf construction uses the is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L221-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L221-L247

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

theorem LateralTheory.EtaleFoundations.conePf.isTensor (hc : τ.Compat τ' f (𝟙 J) u) (hτ : τ.IsTensor) (hτ' : τ'.IsTensor) : (σ τ τ' f u hc).IsTensor := by sorry
