-- Prove2me | Theorems.hex_19.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_loss_product_abs_bound
-- name    : Formalism.MainNotions.BridgeLemma.loss_product_abs_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:58:00.145725+00:00
-- url     : https://prove2.me/theorems/195f3e77-df3f-55b4-a0a9-0c40240ebbf0
-- title:
--   Bridge Lemma: loss product abs bound
-- statement:
--   The Bridge Lemma construction uses the loss product abs bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L782-L808
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L782-L808

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable {ι : Type}
variable [Fintype ι]

theorem Formalism.MainNotions.BridgeLemma.loss_product_abs_bound (P : Finset ι) (E : List ℕ) (Dn : ι → ℕ → ℝ) (X B e : ℝ)
    (hB : 1 ≤ B) (he : 0 ≤ e)
    (hD : ∀ l ∈ E, ∀ v, 0 < Dn v l) (hDp : ∀ l ∈ E, 1 ≤ ∏ v, Dn v l)
    (hDX : ∀ l ∈ E, ∏ v, max 1 (Dn v l) ≤ X) :
    ∏ v ∈ P, (B * (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1) ^ e ≤
      (B ^ Fintype.card ι * X ^ E.length) ^ e := by sorry
