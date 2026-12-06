-- Prove2me | Theorems.hex_07.hex_73.Thm_GlobalTheory_exists_monic_simple_root_generator_residue
-- name    : GlobalTheory.exists_monic_simple_root_generator_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:48:14.128468+00:00
-- url     : https://prove2.me/theorems/0773cd31-976c-5c31-86c1-e753d118418c
-- title:
--   Global Theory: exists monic simple root generator residue
-- statement:
--   The Global Theory construction uses the exists monic simple root generator residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonicSimpleRootGeneratorResidue.lean#L7-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonicSimpleRootGeneratorResidue.lean#L7-L62

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicSimpleRootGeneratorResidue
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal Polynomial
open GlobalTheory

theorem GlobalTheory.exists_monic_simple_root_generator_residue : ∀ (O R' Ω : Type) [CommRing O] [IsLocalRing O] [CommRing R']
    [IsLocalRing R'] [Field Ω] (φ' : O →+* R') (u' : R' →+* Ω), IsEtaleCompletion φ' →
    ((residue R').comp φ').FormallyUnramified → RingHom.ker u' = maximalIdeal R' →
    ∃ (G : Polynomial O) (β : Ω), G.Monic ∧ (G.map (u'.comp φ')).eval β = 0 ∧
      (G.map (u'.comp φ')).derivative.eval β ≠ 0 ∧
      ∀ r : R', ∃ q : Polynomial O, u' r = (q.map (u'.comp φ')).eval β := by sorry
