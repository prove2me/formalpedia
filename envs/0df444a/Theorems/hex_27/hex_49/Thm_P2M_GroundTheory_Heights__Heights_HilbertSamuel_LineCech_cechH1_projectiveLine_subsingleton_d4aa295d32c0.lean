-- Prove2me | Theorems.hex_27.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechH1_projectiveLine_subsingleton_d4aa295d32c0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechH1_projectiveLine_subsingleton_d4aa295d32c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:46.839021+00:00
-- url     : https://prove2.me/theorems/274987bb-1ddd-5c1c-b266-fe56dc3afefb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech H1 projective Line subsingleton d4aa295d32c0: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech H1 projective Line sub
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech H1 projective Line subsingleton d4aa295d32c0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech H1 projective Line subsingleton d4aa295d32c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L291-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L291-L297

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechH1_projectiveLine_subsingleton_d4aa295d32c0 (c : Unit → ℤ) (hc : 0 ≤ c ()) :
    Subsingleton (KH.cechHc L (KH.quotPart S (⊥ : Ideal (MRingOver S L))) c 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«cechH1_projectiveLine_subsingleton» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechH1_projectiveLine_subsingleton_d4aa295d32c0
