-- Prove2me | Theorems.hex_0b.hex_55.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_lift_comp_inl_incl
-- name    : LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_lift_comp_inl_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:05.408295+00:00
-- url     : https://prove2.me/theorems/0b557c36-6a33-5c6f-bc9a-6a2ed1631e69
-- title:
--   cone Pf: etale mapping cone pairing lift comp inl incl
-- statement:
--   The cone Pf construction uses the etale mapping cone pairing lift comp inl incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L162-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L162-L174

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

theorem LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_lift_comp_inl_incl (hc : τ.Compat τ' f (𝟙 J) u) (U : Scheme.{0}) (w : ℤ) :
    ((σ τ τ' f u hc).lift U w).comp (Q1 f U w) =
      (secL ((mappingCone.inl u).v (w + 1) w (by omega)) U).comp (τ.lift U (w + 1)) := by sorry
