-- Prove2me | Theorems.hex_0b.hex_a5.Thm_GlobalTheory_BSP_FrobRational_core
-- name    : GlobalTheory.BSP.FrobRational.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:48:02.014321+00:00
-- url     : https://prove2.me/theorems/0ba54f1d-2324-526b-bf07-eefba6f1ecfa
-- title:
--   Frob Rational: core
-- statement:
--   The Frob Rational construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeFrobeniusRationalColumns.lean#L17-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeFrobeniusRationalColumns.lean#L17-L66

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_9d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClosedDiscExtensionOfPowDvd
import Definitions.hex_a6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitClosedDiscFrobeniusEisenstein
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_6f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedDiscLinearDisjointOverPowerSeriesStatement
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsFrobeniusEqMulStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.FrobRational

theorem GlobalTheory.BSP.FrobRational.core {S A D D' : Type} [CommRing S] [IsDomain S] [CommRing A] [IsDomain A] [CommRing D] [CommRing D']
    (ev : S →+* A) (t : S →+* D) (i : A →+* D') (j : D →+* D') (hi : Function.Injective i)
    (hj : ∀ a, j (t a) = i (ev a)) (φ : A →+* A) (Φ : D' →+* D') (Ψ : D →+* D)
    (hΦ : ∀ a, Φ (i a) = i (φ a)) (hΨ : ∀ x, Φ (j x) = j (Ψ x))
    (disj : ∀ (x y : A) (f g : D), g ≠ 0 → y ≠ 0 → i x * j g = i y * j f →
      ∃ δ a : S, δ ≠ 0 ∧ ev δ * x = ev a * y)
    {d : ℕ} (lam : S) (hlam : lam ≠ 0) (W : Matrix (Fin d) (Fin d) D') (B : Matrix (Fin d) (Fin d) S)
    (hW : i (ev lam) • W.map Φ = W * B.map (i.comp ev))
    (Y : Matrix (Fin d) (Fin d) A) (Z : Matrix (Fin d) (Fin d) D) (hY : Y.det ≠ 0)
    (hYZ : W * Z.map j = Y.map i) :
    ∃ (δ : S) (A1 : Matrix (Fin d) (Fin d) S), δ ≠ 0 ∧ ev δ • Y.map φ = Y * A1.map ev := by sorry
