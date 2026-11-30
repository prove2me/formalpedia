-- Prove2me | Theorems.hex_28.hex_d1.Thm_PositivityTheory_HtPt_Gd_exists_alt_bis
-- name    : PositivityTheory.HtPt.Gd.exists_alt_bis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:09.902627+00:00
-- url     : https://prove2.me/theorems/28d129ef-1c91-5d56-9910-760924f152d7
-- title:
--   Gd: exists alt bis
-- statement:
--   The Gd construction uses the exists alt bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdDual.lean#L191-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdDual.lean#L191-L270

import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [IsAlgClosed C] [CharZero C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]

theorem PositivityTheory.HtPt.Gd.exists_alt_bis (hv : v.Integers O) (hc : ∀ x, c (c x) = x) (P : HTPoint C O c κ N V Ω) (σ : E →+* C)
    (f : P.omHT (σ.comp c.toRingHom) →ₗ[O] O) :
    ∃ w ∈ P.W' σ, ∀ y (hy : y ∈ P.T),
      P.e w y = algebraMap O C (f ⟨_, proj_ht_mem P (σ.comp c.toRingHom) hy⟩) := by sorry
