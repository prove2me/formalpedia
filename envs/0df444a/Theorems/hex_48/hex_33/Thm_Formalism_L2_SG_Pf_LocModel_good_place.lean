-- Prove2me | Theorems.hex_48.hex_33.Thm_Formalism_L2_SG_Pf_LocModel_good_place
-- name    : Formalism.L2.SG.Pf.LocModel.good_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:18:00.752631+00:00
-- url     : https://prove2.me/theorems/4833cd61-8bdc-596e-a5bd-4fbf46c9dd22
-- title:
--   Loc Model: good place
-- statement:
--   The Loc Model construction uses the good place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L956-L1037
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L956-L1037

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocModel.good_place {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (T T' : ℕ) {n : ℕ} (w : Point D.host.E n)
    (p : PlF D) (hA : Agree δ M p) (hsM : (M p).split = none)
    (hδ1 : δ p ∈ 𝒪[(D.s.atP p).Fp]) (hδ2 : (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp])
    (hUp : (D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE ((uP p : D.host.E)⁻¹) ∈ (D.s.atP p).O)
    (hNp : ∀ b ∈ w.1, ∀ k : Fin 3, b.1 + ((k : ℕ) : D.host.E) ≠ 0 →
      (D.s.atP p).ιE (b.1 + ((k : ℕ) : D.host.E)) ∈ (D.s.atP p).O ∧
        (D.s.atP p).ιE ((b.1 + ((k : ℕ) : D.host.E))⁻¹) ∈ (D.s.atP p).O) :
    (∀ x ∈ (M p).R, (M p).psiR x = 1) ∧ ∃ a, modPt δ T T' p w = some a ∧ (M p).InGLR a := by sorry
