-- Prove2me | Theorems.hex_27.hex_f3.Thm_Formalism_L2_Geo_exists_arMix
-- name    : Formalism.L2.Geo.exists_arMix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:31:49.850209+00:00
-- url     : https://prove2.me/theorems/27f3ee13-499d-568e-9840-bf47205fe4b5
-- title:
--   Geo: exists ar Mix
-- statement:
--   The Geo construction uses the exists ar Mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L456-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L456-L467

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (Tau : Type) [Fintype Tau] (N : ℕ)

theorem Formalism.L2.Geo.exists_arMix (A : Finset ℕ → ℝ → MvPolynomial (DV.Rt Tau N) ℝ →ₗ[ℝ] ℝ)
    (hA : ∀ S R (P : MvPolynomial (DV.Rt Tau N) ℝ) (d : ℕ),
      d ≠ Formalism.DegreeFormula.dimFl Tau N + 1 → P.IsHomogeneous d → A S R P = 0) :
    ∃ M : Finset ℕ → ℝ → ℕ → MvPolynomial (DV.Vm Tau N) ℝ →ₗ[ℝ] ℝ,
      (∀ S R p P, M S R p (DV.tagHT Tau N P) = A (insert p S) R P) ∧
      (∀ S R p P, M S R p (DV.tagDR Tau N P) = A (S.erase p) R P) := by sorry
