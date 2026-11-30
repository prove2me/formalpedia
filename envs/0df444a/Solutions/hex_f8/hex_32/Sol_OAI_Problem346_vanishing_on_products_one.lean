-- Prove2me | solution 1 for OAI.Problem346.vanishing_on_products_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T17:20:34.170876+00:00
-- url     : https://prove2.me/submissions/e2f877dc-4088-4b30-aa78-4f69cff6bcc8

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/VanishingOne.lean:L9-L23
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.vanishing_on_products_one. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap

-- ---- from OAI.RepresentationTheory.FoulkesHowe.VanishingOne ----
namespace OAI

noncomputable section
universe u
namespace Problem346

theorem vanishing_on_products_one (V : Type u) [AddCommGroup V] [Module ℂ V]
    (b : ℕ) (T : SymmetricMultilinearForm 1 b V)
    (h : ∀ u : Fin b → V, T (fun _ => symMonomial b V u) = 0) : T = 0 := by
  have hspan : Submodule.span ℂ (Set.range (symMonomial b V)) = ⊤ := by
    exact (Submodule.span_range_subtype_eq_top_iff (symPowSubmodule b V)
      (fun v => Submodule.subset_span (Set.mem_range_self v))).mpr rfl
  apply MultilinearMap.ext_of_span_eq_top (g := fun (_ : Fin 1) => symMonomial b V)
    (fun _ => hspan)
  intro v
  have hv : (fun i : Fin 1 => symMonomial b V (v i)) =
      (fun _ : Fin 1 => symMonomial b V (v 0)) := by
    funext i
    rw [Fin.eq_zero i]
  rw [hv]
  exact h (v 0)

end Problem346

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem346


theorem solution.{u} : type_of% @_root_.OAI.Problem346.vanishing_on_products_one.{u} := @_root_.OAI.Problem346.vanishing_on_products_one.{u}
