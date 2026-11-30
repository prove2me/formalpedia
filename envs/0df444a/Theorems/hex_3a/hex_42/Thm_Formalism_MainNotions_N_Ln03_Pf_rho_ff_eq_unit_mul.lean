-- Prove2me | Theorems.hex_3a.hex_42.Thm_Formalism_MainNotions_N_Ln03_Pf_rho_ff_eq_unit_mul
-- name    : Formalism.MainNotions.N.Ln03.Pf.rho_ff_eq_unit_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:31:48.25208+00:00
-- url     : https://prove2.me/theorems/3a4299aa-b692-5377-83a7-4958762f5aed
-- title:
--   Pf: rho ff eq unit mul
-- statement:
--   The Pf construction uses the rho ff eq unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/RhoFfEqUnitMul.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/RhoFfEqUnitMul.lean#L21-L42

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_ca.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_RhoFfEqUnitMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n} {ell : ℕ}
    {Λ κ : PowerSeries O} {r : ℕ} {lam : Fin r → Dc W T c}

theorem Formalism.MainNotions.N.Ln03.Pf.rho_ff_eq_unit_mul [IsDomain O] (Hy : LvHyp Lb hR uZ ιZ C c ell Λ κ lam) {j M g η : ℕ} {kind : ℕ → Kind} {b : ℕ → ℕ}
    (hk1b : (lvModel Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).K1b)
    (hU : (lvModel Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).UnitsAt) (hj : j ≤ ell)
    (s : ℕ) (hs : s < ell) :
    ∃ ε : (PowerSeries (KsW W s))ˣ, rhoL hR c s ((baseIdOf hR).Bs.ff' ell j M g) =
      (ε : PowerSeries (KsW W s)) * PowerSeries.X ^ ordF ell j (baseIdOf hR).Bs.ℓ M g s := by sorry
