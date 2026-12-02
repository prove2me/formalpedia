-- Prove2me | Theorems.hex_13.hex_ca.Thm_PositivityTheory_HtPt_Htat_Hens_PointedEtale_exists_hom_root
-- name    : PositivityTheory.HtPt.Htat.Hens.PointedEtale.exists_hom_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:19.29625+00:00
-- url     : https://prove2.me/theorems/13ca8bef-ec5c-57d0-8d04-1b1ba93ab051
-- title:
--   Pointed Etale: exists hom root
-- statement:
--   The Pointed Etale construction uses the exists hom root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L215-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L215-L231

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
open PositivityTheory.HtPt.Htat.Hens.PointedEtale

theorem PositivityTheory.HtPt.Htat.Hens.PointedEtale.exists_hom_root (X : PointedEtale R K) (q : X[X]) (hq : q.Monic) (a₀ : K)
    (h₀ : q.eval₂ X.pt.toRingHom a₀ = 0) (h₁ : (derivative q).eval₂ X.pt.toRingHom a₀ ≠ 0) :
    ∃ (Y : PointedEtale R K) (f : X ⟶ Y) (b : Y), q.eval₂ f.alg.toRingHom b = 0 ∧ Y.pt b = a₀ := by sorry
