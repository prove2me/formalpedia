-- Prove2me | Theorems.hex_43.hex_f3.Thm_GlobalTheory_NL_CrystallineDescent_pow_smul_from_complex
-- name    : GlobalTheory.NL.CrystallineDescent.pow_smul_from_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T21:01:20.351701+00:00
-- url     : https://prove2.me/theorems/43f304df-4dc4-56e2-be54-9d3a970c68bd
-- title:
--   Crystalline Descent: pow smul from complex
-- statement:
--   The Crystalline Descent construction uses the pow smul from complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fClassWachPairJumps.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fClassWachPairJumps.lean#L119-L119

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_2d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassFromWachPairStatement
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExtStatement
import Definitions.hex_9e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvQPowNygaardExtComesFromBaseFieldStatement
import Definitions.hex_a3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseFieldStatement
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCocycleMemImageOfCrystallineStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelationsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValuesStatement
import Definitions.hex_d1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineDescent
set_option maxHeartbeats 4000000

theorem GlobalTheory.NL.CrystallineDescent.pow_smul_from_complex : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (M hh : Let K → ℕ), JumpsLet W T M hh → ∀ κ ∈ H1fIntegralCyclotomicLayer W T, ∃ (c : ℕ) (y z : W.DD T) (hyz : (y, z) ∈ W.divisibleCocycles T), y ∈ invN W T (W.Q ^ mx M) ∧ z ∈ aN W T W.X ∧ W.cl T ⟨(y, z), hyz⟩ = (l ^ c : ℕ) • κ := by sorry
