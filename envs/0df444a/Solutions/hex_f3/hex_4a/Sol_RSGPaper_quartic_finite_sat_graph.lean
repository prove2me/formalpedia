-- Prove2me | solution 1 for RSGPaper.quartic_finite_sat_graph
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:45:00.191561+00:00
-- url     : https://prove2.me/submissions/4476f337-53b6-49cf-b05e-8d5fe55eb435

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_79.hex_aa.Thm_RSGPaper_QuarticGraphReduction_finite_graph
import Theorems.hex_99.hex_e2.Thm_RSGPaper_QuarticSATEncoding_exact_reduction
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticChannelLayout

theorem sum_width (n : ℕ) : (∑ i : Factor, width (fun _ => n) i) = 14*n+2 := by
  rw [Fintype.sum_sum_type]
  simp [width, Finset.sum_const, Fintype.card_prod]

theorem cube_card (n : ℕ) : Fintype.card (Pos n) = 2^n := by
  simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem product_order (d r : ℕ) :
    Fintype.card (Vertex (fun _ => d) (fun _ => r)) = 2^(14*(d+r)+4) := by
  rw [Fintype.card_congr (chart (fun _ => d) (fun _ => r)).coord]
  change Fintype.card (Pos (∑ i : Factor, width (fun _ => d) i) ×
    Pos (∑ i : Factor, width (fun _ => r) i)) = _
  rw [Fintype.card_prod,cube_card,cube_card,← pow_add,sum_width,sum_width]
  congr 1
  omega

theorem order_from_side (side : ℕ) : Fintype.card (Vertex
    (fun _ => positionWidth (firstWidth side)) (fun _ => labelWidth (dataWidth side) (firstWidth side))) =
    2^coloredExponent side := by
  rw [product_order]
  congr 1
  unfold labelWidth positionWidth firstWidth nativeWidth fieldWidth coloredExponent
  omega

theorem colored_exponent_bound (side : ℕ) : coloredExponent side ≤ 12200*(side+1) := by
  unfold coloredExponent dataWidth
  omega

end RSGPaper.QuarticGraphSize

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem graph_order (side : ℕ) :
    Fintype.card (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) =
      2^(17*coloredExponent side+1) := by
  change Fintype.card (VertexAt side × (Bool × Pos (labelDimension side))) = _
  rw [Fintype.card_prod,order_from_side,Fintype.card_prod,Fintype.card_bool,QuarticGraphSize.cube_card]
  have middle : 2*(2 : ℕ)^labelDimension side = 2^(1+labelDimension side) := by
    rw [pow_add,pow_one]
  rw [middle,← pow_add]
  apply congrArg (fun e : ℕ => (2 : ℕ)^e)
  change coloredExponent side + (1+16*coloredExponent side) = 17*coloredExponent side+1
  omega

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATWidth

open RSGRecognition
open QuarticOccurrences
open QuarticChannelLayout

theorem width_pow (φ : Formula) : (side φ)^4 ≤ 81*(formulaSize φ+1) := by
  have length : φ.length ≤ formulaSize φ := Nat.le_add_left _ _
  obtain ⟨large,full⟩ := enough φ
  by_cases tiny : side φ = 3
  · rw [tiny]
    omega
  · have prior : side φ-1 < side φ := by omega
    have small : (side φ-1)^4 < 3*φ.length := by
      have fail := Nat.find_min (side_exists φ) prior
      apply Nat.lt_of_not_ge
      intro would_fit
      exact fail ⟨by omega,would_fit⟩
    calc
      (side φ)^4 ≤ (2*(side φ-1))^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*(side φ-1)^4 := by rw [mul_pow]; rfl
      _ ≤ 81*(formulaSize φ+1) := by omega

private theorem fourth_root_pow (x : ℝ) (nonneg : 0 ≤ x) : (x^4)^(1/4:ℝ) = x := by
  rw [← Real.rpow_natCast,← Real.rpow_mul nonneg]
  norm_num

theorem width_rpow (φ : Formula) :
    (side φ : ℝ) ≤ 3*((formulaSize φ : ℝ)+1)^(1/4:ℝ) := by
  have power : (side φ : ℝ)^4 ≤ (3:ℝ)^4*((formulaSize φ : ℝ)+1) := by
    norm_num
    exact_mod_cast width_pow φ
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (side φ : ℝ)^4) power (by norm_num : (0:ℝ) ≤ 1/4)
  rw [fourth_root_pow _ (by positivity),Real.mul_rpow (by positivity) (by positivity),
    fourth_root_pow _ (by norm_num)] at h
  exact h

end RSGPaper.QuarticSATWidth

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticSATClauses

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)

variable {φ : Formula}

theorem link_mem (p q : Occurrence φ) : (p,q) ∈ linkList φ ↔ Linked p q := by
  classical
  simp [linkList]

theorem color_proper (φ : Formula) {p q : Occurrence φ} (edge : (conflict φ).Adj p q) :
    color φ p ≠ color φ q := by
  classical
  intro same
  let paint := Classical.choice (QuarticColoring.colored φ)
  have code := congrArg (fun j : Channel => j.val) same
  exact paint.valid edge (Fin.ext code)

theorem color_distinct (l : ExpandedClause φ) (belongs : l ∈ allClauses φ) :
    (l.map fun x => color φ x.1).Nodup := by
  rcases List.mem_append.mp belongs with initial | later
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp initial
    unfold original
    rw [List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro p q equal
    by_contra ne
    have distinct : ((i,p) : Occurrence φ) ≠ (i,q) := fun h => ne (congrArg Prod.snd h)
    exact color_proper φ ⟨distinct,Or.inl rfl⟩ equal
  · obtain ⟨⟨p,q⟩,inside,selected⟩ := List.mem_flatMap.mp later
    have linked := (link_mem p q).mp inside
    have distinct : p ≠ q := fun eq => (lt_irrefl _) (eq ▸ linked.1)
    have unlike := color_proper φ ⟨distinct,Or.inr (Or.inl linked)⟩
    have shape : l = [(p,true),(q,false)] ∨ l = [(p,false),(q,true)] := by
      simpa [equalize] using selected
    rcases shape with rfl|rfl <;> simp [unlike]

end RSGPaper.QuarticSATClauses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

theorem lookup_complete (l : ExpandedClause φ) (nodup : (l.map fun x => color φ x.1).Nodup)
    (x : ExpandedLiteral φ) (mem : x ∈ l) :
    lookup φ (color φ x.1) l = some (slots φ x.1,x.2) := by
  induction l with
  | nil => simp at mem
  | cons h ys ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [lookup]
    · obtain ⟨head,tail⟩ := List.nodup_cons.mp nodup
      have different : color φ h.1 ≠ color φ x.1 := by
        intro eq
        apply head
        change color φ h.1 ∈ ys.map (fun y => color φ y.1)
        rw [eq]
        exact List.mem_map_of_mem rest
      simp [lookup,different,ih tail rest]

theorem is_nonempty (l : ExpandedClause φ) (listed : l ∈ allClauses φ) : ∃ x ∈ l, True := by
  rcases List.mem_append.mp listed with primary | links
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp primary
    let j : Fin 3 := 0
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,trivial⟩
  · obtain ⟨⟨p,q⟩,_,occurs⟩ := List.mem_flatMap.mp links
    have shape : l = [(p,true),(q,false)] ∨ l = [(p,false),(q,true)] := by
      simpa [equalize] using occurs
    rcases shape with rfl|rfl
    · exact ⟨(p,true),List.mem_cons_self,trivial⟩
    · exact ⟨(p,false),List.mem_cons_self,trivial⟩

theorem nonempty_clauses (φ : Formula) : NonemptyClauses (clauses φ) := by
  intro c listed
  obtain ⟨l,inside,rfl⟩ := List.mem_map.mp listed
  obtain ⟨x,in_cl, _⟩ := is_nonempty l inside
  exact ⟨color φ x.1,slots φ x.1,x.2,lookup_complete l (color_distinct l inside) x in_cl⟩

end RSGPaper.QuarticSATEncoding

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticSATGraph

open RSGRecognition
open QuarticSATWidth
open QuarticSATEncoding
open QuarticGraphReduction
open QuarticGraphSize

theorem bounded_order (φ : Formula) :
    Nat.cast (R := ℝ) ((2 : ℕ)^(17*coloredExponent (side φ)+1)) ≤
      (2 : ℝ)^(829601*((formulaSize φ : ℝ)+1)^(1/4:ℝ)) := by
  let root : ℝ := ((formulaSize φ : ℝ)+1)^(1/4:ℝ)
  have formula_ge : (1 : ℝ) ≤ (formulaSize φ : ℝ)+1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (formulaSize φ)]
  have root_ge : 1 ≤ root := Real.one_le_rpow formula_ge (by norm_num)
  have side_ge : (side φ : ℝ)+1 ≤ 4*root := by
    linarith [width_rpow φ]
  have exponent_le : (coloredExponent (side φ) : ℝ) ≤ 12200*((side φ : ℝ)+1) := by
    exact_mod_cast colored_exponent_bound (side φ)
  have bound : ((17*coloredExponent (side φ)+1 : ℕ) : ℝ) ≤ 829601*root := by
    push_cast
    linarith
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) bound

/-- The finite reduction for Theorem 5.2, including both directions and the promised graph structure. -/
theorem finite_sat_graph (φ : Formula) :
    ∃ (U : Type) (finite : Fintype U) (G : SimpleGraph U) (ch : BinaryChart U),
      let n := @Fintype.card U finite
      2 ≤ n ∧ (n : ℝ) ≤ (2 : ℝ)^(829601*((formulaSize φ : ℝ)+1)^(1/4:ℝ)) ∧
      G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
      HasSystem G .vertex ∧ HasSystem G .edge ∧ (∀ g ∈ GraphAut G, InChart ch g) ∧
      (IsRSG G ↔ Satisfiable φ) := by
  have positive : 0 < side φ := lt_of_lt_of_le (by decide : 0 < 3) (enough φ).1
  obtain ⟨plants,connected,transitive,bipartite,rs,prime,two,nil,vertex,edge,charted⟩ :=
    finite_graph (clauses φ) positive (nonempty_clauses φ)
  let G := ColorRemovalGraph.graph (basePalette (clauses φ)) plants
  refine ⟨_,inferInstance,G,QuarticUncoloredChart.extended (baseChart (side φ)) (labelDimension (side φ)),
    ?_,?_,connected,transitive,bipartite,prime,two,nil,vertex,edge,charted,rs.trans (exact_reduction φ)⟩
  · rw [graph_order]
    change (2 : ℕ)^1 ≤ 2^(17*coloredExponent (side φ)+1)
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  · rw [graph_order]
    exact bounded_order φ

end RSGPaper.QuarticSATGraph

end

theorem solution :
∀ (φ : RSGRecognition.Formula),
  ∃ (U : Type) (finite : Fintype U) (G : SimpleGraph U) (ch : RSGPaper.BinaryChart U),
    have n := @Fintype.card U finite;
    2 ≤ n ∧
      (n : ℝ) ≤ (2 : ℝ) ^ (829601 * ((RSGPaper.formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
        G.Connected ∧
          RSGPaper.IsVertexTransitive G ∧
            G.IsBipartite ∧
              RSGPaper.NoNontrivialModule G ∧
                IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                  Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                    RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                        (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart ch g) ∧
                          (RSGRecognition.IsRSG G ↔ RSGRecognition.Satisfiable φ) := RSGPaper.QuarticSATGraph.finite_sat_graph
#print axioms solution
