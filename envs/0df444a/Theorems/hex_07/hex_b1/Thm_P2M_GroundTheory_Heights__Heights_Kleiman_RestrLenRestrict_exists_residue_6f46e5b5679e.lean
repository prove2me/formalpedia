-- Prove2me | Theorems.hex_07.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrLenRestrict_exists_residue_6f46e5b5679e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_RestrLenRestrict_exists_residue_6f46e5b5679e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:10:33.129513+00:00
-- url     : https://prove2.me/theorems/07b1db29-836d-5076-be23-f3e18e5e5701
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Restr Len Restrict exists residue 6f46e5b5679e: P2 M Ground Theory Heights  Heights Kleiman Restr Len Restrict exists residue 6f46e5b5679e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Restr Len Restrict exists residue 6f46e5b5679e construction uses the P2 M Ground Theory Heights  Heights Kleiman Restr Len Restrict exists residue 6f46e5b5679e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PRestrLenRestrict.lean#L351-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PRestrLenRestrict.lean#L351-L358

import Mathlib
import Definitions.hex_7b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenRestrictSt
import Definitions.hex_e3.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionLocal
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_77.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrLenRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.RestrLenRestrict

theorem P2M_GroundTheory_Heights__Heights_Kleiman_RestrLenRestrict_exists_residue_6f46e5b5679e {k : Type u} [Field k] {R : Type w} [CommRing R] [Algebra k R] (P : Ideal R)
    [P.IsPrime] : ∃ (K : Type w) (_ : Field K) (_ : Algebra k K) (ψ : R →ₐ[k] K), RingHom.ker ψ = P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«RestrLenRestrict».«exists_residue» := P2M_GroundTheory_Heights__Heights_Kleiman_RestrLenRestrict_exists_residue_6f46e5b5679e
