-- Prove2me | Theorems.hex_0f.hex_5d.Thm_LateralTheory_E_FiniteChartSurjPf_exists_idem
-- name    : LateralTheory.E.FiniteChartSurjPf.exists_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:32.22184+00:00
-- url     : https://prove2.me/theorems/0f5d5e60-420d-5063-9a4e-6cce0f498c43
-- title:
--   Finite Chart Surj Pf: exists idem
-- statement:
--   The Finite Chart Surj Pf construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L133-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiniteChartSurjPf.lean#L133-L183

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

theorem LateralTheory.E.FiniteChartSurjPf.exists_idem {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A)
    (hid : LateralTheory.E.LChartPf.IdemLiftInt A I) (φ : A' →ₐ[A] A ⧸ I) (S : Subalgebra A A') [Module.Finite A S]
    (hP : RingHom.ker (φ.comp S.val) ≤ RingHom.ker (φ.comp S.val) ^ 2 ⊔ I.map (algebraMap A S)) :
    ∃ e : S, IsIdempotentElem e ∧ φ e.1 = 1 ∧
      ∀ p ∈ RingHom.ker (φ.comp S.val), e * p ∈ I.map (algebraMap A S) := by sorry
