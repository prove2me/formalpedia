-- Prove2me | Theorems.hex_2e.hex_ca.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AgreementOfOrders_OrdersAgree_ne_top_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders.OrdersAgree.ne_top_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:48.153867+00:00
-- url     : https://prove2.me/theorems/2ecaa445-0d09-5e98-b947-a58b17bebfa5
-- title:
--   Orders Agree: ne top iff
-- statement:
--   The Orders Agree construction uses the ne top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/AgreementOfOrders.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/AgreementOfOrders.lean#L28-L33

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_77.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders.OrdersAgree.ne_top_iff {h : GenFrEx Xo c} {Z : Comp Xo c} {ord : WTZ E → AC Z → ℤ} {q : QPt Xo c}
    (hq : OrdersAgree h Z ord q) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) :
    ordQ Xo c q f ≠ ⊤ ↔ evC h Z f ≠ 0 := by sorry
