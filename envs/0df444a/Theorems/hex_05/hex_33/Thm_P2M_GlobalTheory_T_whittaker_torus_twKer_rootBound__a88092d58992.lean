-- Prove2me | Theorems.hex_05.hex_33.Thm_P2M_GlobalTheory_T_whittaker_torus_twKer_rootBound__a88092d58992
-- name    : P2M_GlobalTheory_T_whittaker_torus_twKer_rootBound__a88092d58992
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:23:57.511362+00:00
-- url     : https://prove2.me/theorems/0533e5db-6079-5160-8b98-8368d6800dfc
-- title:
--   P2 M Global Theory T whittaker torus tw Ker root Bound  a88092d58992: P2 M Global Theory T whittaker torus tw Ker root Bound  a88092d58992
-- statement:
--   The P2 M Global Theory T whittaker torus tw Ker root Bound  a88092d58992 construction uses the P2 M Global Theory T whittaker torus tw Ker root Bound  a88092d58992 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WhittakerTorusTwKerRootBoundStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WhittakerTorusTwKerRootBoundStatement.lean#L12-L13

import Mathlib
import Definitions.hex_84.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerTorusTwKerRootBound
import Mathlib
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_59.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerTorusTwKerRootBoundStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_whittaker_torus_twKer_rootBound__a88092d58992 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V) (l : Module.Dual ℂ V), IsFunctional ψ ρ l → ∀ (a b : ℕ) (h : ∑ i, ![a, b] i = n) (i j : Fin n), i.val + 1 = a → j.val = a → ∀ x ∈ twKer ρ (unipRad k (stdBlocks ![a, b] h)) 1, ∃ r : kˣ, ∀ t : Fin n → kˣ, l (ρ (diagT k (Fin n) t) x) ≠ 0 → valuation k (r : k) ≤ valuation k ((t i : k) / t j) := by sorry

alias «GlobalTheory».«T».«whittaker_torus_twKer_rootBound'» := P2M_GlobalTheory_T_whittaker_torus_twKer_rootBound__a88092d58992
