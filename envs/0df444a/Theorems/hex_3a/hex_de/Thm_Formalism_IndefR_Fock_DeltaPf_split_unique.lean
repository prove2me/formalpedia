-- Prove2me | Theorems.hex_3a.hex_de.Thm_Formalism_IndefR_Fock_DeltaPf_split_unique
-- name    : Formalism.IndefR.Fock.DeltaPf.split_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:37.882856+00:00
-- url     : https://prove2.me/theorems/3adeb28c-992f-548b-9e68-1b52c232e0da
-- title:
--   Delta Pf: split unique
-- statement:
--   The Delta Pf construction uses the split unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L58-L81

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL

theorem Formalism.IndefR.Fock.DeltaPf.split_unique {σ : Type*} {A B : Set σ} (hAB : Disjoint A B) {x y a b : σ →₀ ℕ}
    (hx : (↑x.support : Set σ) ⊆ A) (hy : (↑y.support : Set σ) ⊆ B) (ha : (↑a.support : Set σ) ⊆ A)
    (hb : (↑b.support : Set σ) ⊆ B) (h : x + y = a + b) : x = a ∧ y = b := by sorry
