-- Prove2me | Theorems.hex_20.hex_c7.Thm_GlobalTheory_RelabDR_antisymm_prod_rename
-- name    : GlobalTheory.RelabDR.antisymm_prod_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:40.797754+00:00
-- url     : https://prove2.me/theorems/20c7c5bf-63f4-5560-bdbc-e837a021c3a2
-- title:
--   Relab DR: antisymm prod rename
-- statement:
--   The Relab DR construction uses the antisymm prod rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminant.lean#L14-L24

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Definitions.hex_2b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminant
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR

theorem GlobalTheory.RelabDR.antisymm_prod_rename {ι : Type} [Fintype ι] (m : ι → ℕ) (P : ∀ a, MvPolynomial (Fin (m a)) ℝ) :
    GlobalTheory.GoodMetric.antisymm (∏ a, rename (fun i : Fin (m a) => (⟨a, i⟩ : GlobalTheory.GoodMetric.Root m)) (P a)) =
      ∏ a, rename (fun i : Fin (m a) => (⟨a, i⟩ : GlobalTheory.GoodMetric.Root m))
        (∑ v : Equiv.Perm (Fin (m a)), ((Equiv.Perm.sign v : ℤˣ) : ℤ) • rename v (P a)) := by sorry
