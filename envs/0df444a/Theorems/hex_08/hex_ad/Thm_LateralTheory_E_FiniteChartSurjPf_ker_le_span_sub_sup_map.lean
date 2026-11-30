-- Prove2me | Theorems.hex_08.hex_ad.Thm_LateralTheory_E_FiniteChartSurjPf_ker_le_span_sub_sup_map
-- name    : LateralTheory.E.FiniteChartSurjPf.ker_le_span_sub_sup_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:51.455137+00:00
-- url     : https://prove2.me/theorems/08adfac8-29a4-4e55-b8bb-c5cd717d2eb5
-- title:
--   Finite Chart Surj Pf: ker le span sub sup map
-- statement:
--   The Finite Chart Surj Pf construction uses the ker le span sub sup map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L98-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L98-L121

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.FiniteChartSurjPf.ker_le_span_sub_sup_map {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I)
    (S : Subalgebra A A') {n : ℕ} (t : Fin n → S) (ht : Submodule.span A (Set.range t) = ⊤) (a : Fin n → A)
    (ha : ∀ i, Ideal.Quotient.mk I (a i) = φ (t i).1) :
    RingHom.ker (φ.comp S.val) ≤ Ideal.span (Set.range fun i => t i - algebraMap A S (a i)) ⊔
      I.map (algebraMap A S) := by sorry
