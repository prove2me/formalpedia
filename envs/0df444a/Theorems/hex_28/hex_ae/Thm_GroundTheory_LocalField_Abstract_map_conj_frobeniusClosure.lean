-- Prove2me | Theorems.hex_28.hex_ae.Thm_GroundTheory_LocalField_Abstract_map_conj_frobeniusClosure
-- name    : GroundTheory.LocalField.Abstract.map_conj_frobeniusClosure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:39:52.474896+00:00
-- url     : https://prove2.me/theorems/28ae4023-bce9-5454-9e4a-c384804e7bad
-- title:
--   Abstract: map conj frobenius Closure
-- statement:
--   The Abstract construction uses the map conj frobenius Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Functoriality.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Functoriality.lean#L42-L66

import Mathlib
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger
variable {G : Type*} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.LocalField.Abstract.map_conj_frobeniusClosure (d : G →* Multiplicative ℤ̂) (L : Subgroup G) (x ρ : G) :
    (frobeniusClosure d L x).map (MulAut.conj ρ).toMonoidHom =
      frobeniusClosure d (L.map (MulAut.conj ρ).toMonoidHom) (ρ * x * ρ⁻¹) := by sorry
