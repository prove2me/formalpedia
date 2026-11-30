-- Prove2me | Theorems.hex_0a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:32.528206+00:00
-- url     : https://prove2.me/theorems/0ad75fdb-d0ab-5bf0-8e5e-e9087348ba06
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cech D zero eq zero 2f833dfd3279: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cech D zero eq zero 2f833dfd3279
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cech D zero eq zero 2f833dfd3279 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cech D zero eq zero 2f833dfd3279 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L403-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L403-L503

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (S : Type) [CommRing S]
variable {S}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (z : KH.CechC S ι M 0)
    (I : KH.Cell K ι 1)
    (hz : ∀ J J' : KH.Cell K ι 0, (∀ k, J.1 k ⊆ I.1 k) → (∀ k, J'.1 k ⊆ I.1 k) →
      KH.cellRes S M J.1 I.1 (z J) = KH.cellRes S M J'.1 I.1 (z J')) :
    KH.cechD S ι M 0 z I = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«cechD_zero_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
