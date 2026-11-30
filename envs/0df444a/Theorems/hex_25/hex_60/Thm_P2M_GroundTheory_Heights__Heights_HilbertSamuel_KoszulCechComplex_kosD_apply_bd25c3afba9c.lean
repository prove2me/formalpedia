-- Prove2me | Theorems.hex_25.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:18.914939+00:00
-- url     : https://prove2.me/theorems/25605867-e595-563f-bc6d-1ccbf6d17ead
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D apply bd25c3afba9c: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D apply bd25c3afba9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D apply bd25c3afba9c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D apply bd25c3afba9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L247-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L247-L256

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c {V : Ideal (MRingOver S ι)} {R : ℕ} (z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0) (p n : ℕ)
    (φ : KosC S ι V R (p + 1) n) (J : {J : Finset (Fin R) // J.card = p}) (I : KH.Cell K ι n) :
    kosD z p n φ J I = ∑ j : Fin R, if j ∈ J.1 then 0 else
      (kosSign J.1 j : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
        (restrict0 (z j) I * kosExt φ (insert j J.1) I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«kosD_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
