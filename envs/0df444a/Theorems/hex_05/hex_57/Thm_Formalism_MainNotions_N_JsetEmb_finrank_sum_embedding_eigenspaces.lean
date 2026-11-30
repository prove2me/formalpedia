-- Prove2me | Theorems.hex_05.hex_57.Thm_Formalism_MainNotions_N_JsetEmb_finrank_sum_embedding_eigenspaces
-- name    : Formalism.MainNotions.N.JsetEmb.finrank_sum_embedding_eigenspaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:36:14.488209+00:00
-- url     : https://prove2.me/theorems/0557e1ca-380f-49ad-9cfe-f36ba71b8674
-- title:
--   Jset Emb: finrank sum embedding eigenspaces
-- statement:
--   The Jset Emb construction uses the finrank sum embedding eigenspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L95-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L95-L162

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]

theorem Formalism.MainNotions.N.JsetEmb.finrank_sum_embedding_eigenspaces [FiniteDimensional Qp K] [Algebra.IsSeparable Qp K] [Fintype (K →ₐ[Qp] LL)]
    (hcard : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K)
    (m : K →+* Module.End LL M)
    (hm : ∀ q, m (algebraMap Qp K q) = algebraMap LL _ (algebraMap Qp LL q))
    (W : Submodule LL M) [FiniteDimensional LL W] (hW : ∀ c x, x ∈ W → m c x ∈ W) :
    finrank LL W = ∑ τ : K →ₐ[Qp] LL,
      finrank LL ↥(W ⊓ ⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id)) := by sorry
