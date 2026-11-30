-- Prove2me | Theorems.hex_0e.hex_21.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_unit_bound_of_estimates
-- name    : Formalism.MainNotions.BridgeLemma.nongeneric_unit_bound_of_estimates
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:41.273132+00:00
-- url     : https://prove2.me/theorems/0e212a36-a21d-5b23-be1e-26f18a8700a4
-- title:
--   Bridge Lemma: nongeneric unit bound of estimates
-- statement:
--   The Bridge Lemma construction uses the nongeneric unit bound of estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L513-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L513-L528

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.nongeneric_unit_bound_of_estimates {D : D7} (large₂ : SizeData₂ D) (h : UniformConstantsAndStatements.LargenessConstants) {u u' : D.what₂.Word} {Cn : ℝ} {X : TermTie D}
    (Y : LoopTie D large₂ X u u' Cn) (μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (hsec : ∀ τ, Formalism.QuantumDeterminants.IsSection D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (μsec τ))
    {CM Ce secondBesselConstant K A Cb : ℝ} (hH : UniformConstantsAndStatements.Hyp D large₂ h) (h8 : UniformConstantsAndStatements.adm8 D large₂ h CM Ce) (h7b : UniformConstantsAndStatements.ConjugateSelfDualCharacter D secondBesselConstant)
    (O : NGObj D u u') (h1 : StepClass O (∑' p : ngOne D u u', D.s.pval p.1).re)
    (h24 : ∀ cInf constP dens, MainCount D u u' CM cInf constP dens →
      StepMean O ((2 : ℝ) ^ (-((D.R.k : ℝ) - 2 * (D.R.rS : ℝ) - 5)) * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ)))
        (cInf * ∏' p, constP p) (A * ((D.R.rS : ℝ) + 1) ^ 2))
    (hB : StepB O (A * ((D.R.rS : ℝ) + 1) ^ 2) (Real.exp (Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L))
      (∏ τ, MMv D u u' (Y.A τ) (μsec τ)))
    (hK : 0 ≤ K) (hCB2 : 1 ≤ secondBesselConstant) (hCn : 0 ≤ Cn) (hCM : 0 ≤ CM) (he0 : 0 ≤ eSum D Ce) (he : eSum D Ce ≤ 1) :
    gaG D * (∑' p : ngOne D u u', D.s.pval p.1).re ≤
      (2 : ℝ) ^ (-((D.R.k : ℝ) - 2 * (D.R.rS : ℝ) - 5)) *
        Real.exp ((K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar := by sorry
