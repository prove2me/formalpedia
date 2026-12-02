-- Prove2me | Theorems.hex_07.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:45.820913+00:00
-- url     : https://prove2.me/theorems/07b178d6-9e85-5470-b02d-da6f9a086b9e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part eq mk 930bf9424cec: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part eq mk 930bf9424c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part eq mk 930bf9424cec construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section quot Part eq mk 930bf9424cec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L27-L49

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec {c : K → ℤ} {m : MRingOver S ι ⧸ V} (hm : m ∈ KH.quotPart S V c) (h0 : m ≠ 0) :
    (∀ k, 0 ≤ c k) ∧ ∃ p, IsMultiHomog p (fun k => (c k).toNat) ∧ Ideal.Quotient.mk V p = m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«quotPart_eq_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec
