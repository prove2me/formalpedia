-- Prove2me | Theorems.hex_2d.hex_c6.Thm_Formalism_L2_Col_card_orbits_fibred
-- name    : Formalism.L2.Col.card_orbits_fibred
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:26:02.072166+00:00
-- url     : https://prove2.me/theorems/2dc68e81-8038-5037-b07d-468cf7b5526d
-- title:
--   Col: card orbits fibred
-- statement:
--   The Col construction uses the card orbits fibred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L376-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L376-L444

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {A H D D₀ : Type} [Group A] [Group H] [MulAction (A × H) D] [MulAction A D₀]

theorem Formalism.L2.Col.card_orbits_fibred (pr : D → D₀) (hpr : ∀ (g : A × H) (d : D), pr (g • d) = g.1 • pr d)
    [Finite (MulAction.orbitRel.Quotient A D₀)] [Finite H] (hstab : ∀ x : D₀, Finite (MulAction.stabilizer A x))
    (hfree : ∀ (g : A × H) (d : D), g • d = d → g = 1) (F : ℕ)
    (hfin : ∀ x : D₀, Finite {d : D // pr d = x}) (hF : ∀ x : D₀, Nat.card {d : D // pr d = x} = F)
    (rep : MulAction.orbitRel.Quotient A D₀ → D₀)
    (hrep : ∀ c, (Quotient.mk'' (rep c) : MulAction.orbitRel.Quotient A D₀) = c) :
    (Nat.card (MulAction.orbitRel.Quotient (A × H) D) : ℝ) =
      (∑ᶠ c : MulAction.orbitRel.Quotient A D₀, ((Nat.card (MulAction.stabilizer A (rep c)) : ℕ) : ℝ)⁻¹) *
        ((F : ℝ) / (Nat.card H : ℕ)) := by sorry
