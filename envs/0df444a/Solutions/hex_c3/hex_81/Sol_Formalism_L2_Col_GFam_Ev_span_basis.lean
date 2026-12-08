-- Prove2me | solution 1 for Formalism.L2.Col.GFam.Ev.span_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:09:17.573995+00:00
-- url     : https://prove2.me/submissions/722099bb-a3e8-4aa1-8969-dc579dc7cb5b

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFam.Ev
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι K F.Forms) :
    Submodule.span ℂ (Set.range fun a => E.emb (b a)) = E.Fi := by
  refine le_antisymm (Submodule.span_mono ?_) ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨b a, rfl⟩
  · unfold Fi
    rw [Submodule.span_le]
    rintro _ ⟨φ, rfl⟩
    rw [← b.sum_repr φ, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Formalism.L2.Col.GFam.Ev
