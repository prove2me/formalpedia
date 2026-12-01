-- Prove2me | solution 1 for RSGPaper.QuarticNumericCompileExact.output_correct_with_generator_cap
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:11:29.158229+00:00
-- url     : https://prove2.me/submissions/788f3153-5a1c-47db-93e2-b172a88d0c3c

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_aa.hex_26.Thm_RSGPaper_QuarticNumericCompileOutput_exact_with_generator_cap
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false

namespace RSGRecognition.FormulaEncoding

def literalWord (literal : Literal) : Word :=
  literal.2 :: frame literal.1.bits

theorem formulaWord_cons (clause : Clause) (rest : Formula) :
    formulaWord (clause :: rest) =
      literalWord (clause 0) ++ literalWord (clause 1) ++
        literalWord (clause 2) ++ formulaWord rest := by
  simp [formulaWord, literalWord, List.ofFn_succ, List.append_assoc]

end RSGRecognition.FormulaEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]
def toFormula (cs : Clauses) : Formula := cs.map toClause

@[simp] theorem toClause_fromClause (c : Clause) : toClause (fromClause c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem toFormula_fromFormula (F : Formula) : toFormula (fromFormula F) = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change toClause (fromClause c) :: toFormula (fromFormula cs) = c :: cs
    rw [toClause_fromClause, ih]

theorem renderLiteral_eq (l : Literal) :
    renderLiteral l = RSGRecognition.FormulaEncoding.literalWord l := by
  simp [renderLiteral, RSGRecognition.FormulaEncoding.literalWord, RSGRecognition.frame]

theorem renderFormula_eq (cs : Clauses) : renderFormula cs = formulaWord (toFormula cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change renderClause c ++ renderFormula cs = formulaWord (toClause c :: toFormula cs)
    rw [ih, RSGRecognition.FormulaEncoding.formulaWord_cons]
    simp only [renderClause, renderLiteral_eq, List.append_assoc]
    rfl

private theorem readLiteral_append (l : Literal) (tail : RSGRecognition.Word) :
    readLiteral (renderLiteral l ++ tail) = (l, tail) := by
  rcases l with ⟨n, sign⟩
  have numberFrame : (n.bits.map (fun _ => true) ++ false :: n.bits) =
      QuantumMaxCutEnergy.encodeNumber n := by
    simp [QuantumMaxCutEnergy.encodeNumber, QMCNumericRuntime.encodeNat_eq_bits]
  change readLiteral (sign :: ((n.bits.map (fun _ => true) ++ false :: n.bits) ++ tail)) = _
  rw [numberFrame]
  simp [readLiteral, QMCNumericRuntime.readNat_append]

private theorem readClause_append (c : Triple) (tail : RSGRecognition.Word) :
    readClause (renderClause c ++ tail) = (c, tail) := by
  rcases c with ⟨a, b, c⟩
  simp [readClause, renderClause, List.append_assoc, readLiteral_append]

private theorem fold_empty (fuel : RSGRecognition.Word) (cs : Clauses) :
    fuel.foldl step ([], cs) = ([], cs) := by
  induction fuel with
  | nil => rfl
  | cons b fuel ih => simpa only [List.foldl_cons, step, List.isEmpty_nil, if_true] using ih

private theorem fold_render (cs : Clauses) (fuel : RSGRecognition.Word) (acc : Clauses)
    (enough : cs.length ≤ fuel.length) :
    fuel.foldl step (renderFormula cs, acc) = ([], cs.reverse ++ acc) := by
  induction cs generalizing fuel acc with
  | nil => simpa [renderFormula] using fold_empty fuel acc
  | cons c cs ih =>
    cases fuel with
    | nil => simp at enough
    | cons b fuel =>
      have rest : cs.length ≤ fuel.length := by simpa using enough
      have next : renderFormula (c :: cs) = renderClause c ++ renderFormula cs := rfl
      have nonempty : (renderFormula (c :: cs)).isEmpty = false := by
        simp [next, renderClause, renderLiteral]
      change fuel.foldl step (step (renderFormula (c :: cs), acc) b) = _
      rw [show step (renderFormula (c :: cs), acc) b = (renderFormula cs, c :: acc) by
        unfold step
        change (if (renderFormula (c :: cs)).isEmpty then _ else _) = _
        rw [nonempty]
        simp [next, readClause_append]]
      rw [ih fuel (c :: acc) rest]
      simp [List.reverse_cons, List.append_assoc]

private theorem length_render (cs : Clauses) : cs.length ≤ (renderFormula cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change cs.length + 1 ≤ (renderClause c ++ renderFormula cs).length
    rw [List.length_append]
    have nonempty : 1 ≤ (renderClause c).length := by
      simp [renderClause, renderLiteral]
    omega

@[simp] theorem parse_render (cs : Clauses) : parse (renderFormula cs) = cs := by
  simp [parse, fold_render cs _ [] (length_render cs)]

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATWidth

open RSGRecognition
open QuarticOccurrences
open QuarticChannelLayout

theorem least (φ : Formula) (d : ℕ) (wide : 3 ≤ d) (room : 3*φ.length ≤ d^4) : side φ ≤ d :=
  Nat.find_min' (side_exists φ) ⟨wide,room⟩

theorem before (φ : Formula) {d : ℕ} (small : d < side φ) : ¬(3 ≤ d ∧ 3*φ.length ≤ d^4) :=
  Nat.find_min (side_exists φ) small

end RSGPaper.QuarticSATWidth

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticPaddingInput

open RSGRecognition
open QuarticSATWidth
open QuarticPaddingMachine
open VIGSATParser
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

theorem search_length (cs : Clauses) : (searchFuel cs).length = 4*(cs.length+1) := by
  simp [searchFuel,scaleTwo_length]

theorem side_bound (cs : Clauses) : side (toFormula cs) < (searchFuel cs).length := by
  let m := cs.length
  let d := 3*m+3
  have length : (toFormula cs).length = m := by simp [toFormula,m]
  have power : 3*(toFormula cs).length ≤ d^4 := by
    rw [length]
    calc
      _ ≤ d := by unfold d; omega
      _ = d^1 := (pow_one d).symm
      _ ≤ d^4 := Nat.pow_le_pow_right (by unfold d; omega) (by decide)
  have choose_le := least (toFormula cs) d (by unfold d; omega) power
  rw [search_length]
  unfold d m at choose_le
  omega

theorem chosen_correct (cs : Clauses) : chosen cs = side (toFormula cs) := by
  unfold chosen
  apply (List.findIdx_eq (by simpa using side_bound cs)).mpr
  have length : (toFormula cs).length = cs.length := by simp [toFormula]
  constructor
  · simp only [List.getElem_range,accepts,Bool.and_eq_true,decide_eq_true_eq]
    simpa only [length] using enough (toFormula cs)
  · intro j less
    have below := before (toFormula cs) less
    simp only [List.getElem_range,accepts,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    rw [length] at below
    exact fun h₁ h₂ => below ⟨h₁,h₂⟩

theorem tokens_length (cs : Clauses) : (tokens cs).length = 2^20*(side (toFormula cs)+1) := by
  simp only [tokens,scaleTwo_length,List.length_cons,List.length_take,chosen_correct]
  rw [Nat.min_eq_left (side_bound cs).le]

theorem formula_tokens (φ : Formula) : (tokens (parse (formulaWord φ))).length = 2^20*(side φ+1) := by
  rw [tokens_length]
  have rendering : renderFormula (fromFormula φ) = formulaWord φ := by simp [renderFormula_eq]
  rw [← rendering,parse_render,toFormula_fromFormula]

end RSGPaper.QuarticPaddingInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticPaddingPipeline

open RSGRecognition
open QuarticPaddingMachine
open QuarticPaddingInput
open QuarticSATWidth
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem normalized_of_formula (φ : Formula) : SATNormalize.normalize (formulaWord φ) = formulaWord φ := by
  have rendering : VIGSATParser.renderFormula (VIGSATParser.fromFormula φ) = formulaWord φ :=
    (VIGSATParser.renderFormula_eq _).trans (congrArg formulaWord (VIGSATParser.toFormula_fromFormula φ))
  rw [← rendering]
  simp [SATNormalize.normalize,VIGSATParser.canonical]

theorem count_of_formula (φ : Formula) : (count (formulaWord φ)).length = 2^20*(side φ+1) := by
  unfold count
  rw [normalized_of_formula]
  exact formula_tokens φ

attribute [local irreducible] formulaSize threeSATSize

end RSGPaper.QuarticPaddingPipeline

end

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
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticCompilerSizes

open RSGRecognition
open EIGNumericRuntime
open QuarticSATWidth
open QuarticPaddingPipeline
open QuarticChannelLayout
open QuarticGraphSize
open QuarticCanonicalProfiles
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

def extent (side : ℕ) : ℕ := 2^20*(side+1)

theorem pad_length (φ : Formula) : (padded (formulaWord φ)).2.length = 2^extent (side φ) := by
  simp [padded,QuarticPaddingMachine.result,count_of_formula,extent]

theorem cap_eq (fuel : Word) {k : ℕ} (enough : k ≤ fuel.length) : cap fuel k = 2^k := by
  rw [cap,powerOfTwo_value,List.length_take,Nat.min_eq_left enough]

theorem label_exp (side : ℕ) : labelWidthRaw side ≤ extent side := by
  have w := colored_exponent_bound side
  unfold labelWidthRaw blocks extent
  omega

theorem labelFuel_eq (fuel : Word) (side : ℕ) (room : 2^extent side ≤ fuel.length) :
    (labelFuel fuel side).length = 2^labelWidthRaw side := by
  have target : 2^labelWidthRaw side ≤ fuel.length :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (label_exp side)).trans room
  have index : labelWidthRaw side ≤ fuel.length := (Nat.lt_two_pow_self (n := labelWidthRaw side)).le.trans target
  rw [labelFuel,cap_eq _ index,List.length_take,Nat.min_eq_left target]

theorem table_bound (side : ℕ) :
    QuarticProfileMatrix.tableWidth (posWidth side) (labWidth side) ≤ 2^extent side := by
  let d := posWidth side
  let r := labWidth side
  have room : d+r+5 ≤ extent side := by
    simp only [d,r,extent,posWidth,labWidth,positionWidth,labelWidth,firstWidth,nativeWidth,fieldWidth,dataWidth]
    omega
  have scaling : 2^d*r ≤ (2 : ℕ)^(d+r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := r)).le
  have positive : 0 < (2 : ℕ)^(d+r) := by positivity
  have total : 14*(2^d*r)+4 ≤ 32*(2 : ℕ)^(d+r) := by omega
  have wider : 32*(2 : ℕ)^(d+r) = (2 : ℕ)^(d+r+5) := by
    calc
      _ = (2 : ℕ)^5 * (2 : ℕ)^(d+r) := congrArg (fun x : ℕ => x*(2 : ℕ)^(d+r)) (by decide : 32=(2 : ℕ)^5)
      _ = (2 : ℕ)^(5+(d+r)) := (pow_add 2 5 (d+r)).symm
      _ = _ := congrArg (fun e : ℕ => (2 : ℕ)^e) (Nat.add_comm 5 (d+r))
  rw [wider] at total
  exact total.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) room)

theorem tableFuel_eq (fuel : Word) (side : ℕ) (room : 2^extent side ≤ fuel.length) :
    (tableFuel fuel side).length = QuarticProfileMatrix.tableWidth (posWidth side) (labWidth side) := by
  have d : posWidthRaw side ≤ extent side := by
    simp only [extent,posWidthRaw,posWidth,positionWidth,firstWidth,nativeWidth,fieldWidth,dataWidth]
    omega
  have index : posWidthRaw side ≤ fuel.length :=
    d.trans ((Nat.lt_two_pow_self (n := extent side)).le.trans room)
  rw [tableFuel,cap_eq _ index,List.length_take]
  exact Nat.min_eq_left ((table_bound side).trans room)

end RSGPaper.QuarticCompilerSizes

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticCanonicalResidual
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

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
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

theorem size (side : ℕ) : vertexCount side = 2^(17*QuarticGraphSize.coloredExponent side+1) := by
  have card := Fintype.card_congr (QuarticVertexNumbers.vertexIndex (chart side))
  rw [Fintype.card_fin,graph_order] at card
  exact card.symm

end RSGPaper.QuarticEffectiveExport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericCompileInput

open RSGRecognition
open QuarticNumericCompile
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticPaddingMachine
open QuarticSATEncoding
open QuarticGraphReduction
open QuarticGraphSize
open QuarticEffectiveExport
open QuarticCanonicalProfiles
open VIGSATParser

theorem source (phi : Formula) : (padded (formulaWord phi)).1 = formulaWord phi := rfl

theorem parses (phi : Formula) : parsed (padded (formulaWord phi)) = fromFormula phi := by
  have rendering : renderFormula (fromFormula phi) = formulaWord phi :=
    (renderFormula_eq _).trans (congrArg formulaWord (toFormula_fromFormula phi))
  rw [parsed,source,← rendering,parse_render]

theorem side_exact (phi : Formula) :
    QuarticNumericCompile.side (padded (formulaWord phi)) = QuarticSATWidth.side phi := by
  rw [QuarticNumericCompile.side,parses,QuarticPaddingInput.chosen_correct,toFormula_fromFormula]

private theorem roomy (s : ℕ) : vertexCount s ≤ 2^extent s := by
  rw [size]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  have h := colored_exponent_bound s
  unfold extent
  omega

theorem vertex_budget (phi : Formula) : vertexCount (QuarticSATWidth.side phi) ≤
    (padded (formulaWord phi)).2.length :=
  (roomy _).trans (pad_length phi).ge

theorem label_room (phi : Formula) :
    (labelFuel (padded (formulaWord phi)).2 (QuarticSATWidth.side phi)).length =
      2^labelDimension (QuarticSATWidth.side phi) :=
  labelFuel_eq _ _ (pad_length phi).ge

theorem table_room (phi : Formula) :
    (tableFuel (padded (formulaWord phi)).2 (QuarticSATWidth.side phi)).length =
      TableWidth (QuarticSATWidth.side phi) :=
  tableFuel_eq _ _ (pad_length phi).ge

end RSGPaper.QuarticNumericCompileInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericCompileExact

open RSGRecognition
open QuarticCanonicalProfiles
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticNumericCompileInput
open QuarticNumericCompileOutput
open QuarticNumericKernelCorrect
open QuarticEffectiveExport
open QuarticGraphReduction
open QuarticSATWidth
open QuarticSATEncoding

private theorem build_at_side (x : QuarticPaddingMachine.Accumulator) (s : ℕ)
    (same : QuarticNumericCompile.side x=s) :
    QuarticNumericCompile.buildWithCap x =
      QuarticNumericEmit.encode
        (QuarticNumericCompileOutput.coloring s x.2 (labelFuel x.2 s) (QuarticNumericCompile.steps x))
        (numericGeneratorsWithCap s x.2 (tableFuel x.2 s) (QuarticNumericCompile.steps x)) := by
  subst s
  rfl

theorem output_correct_with_generator_cap (agrees : StepAgreement) : QuarticJointCompiler.CorrectWithCap QuarticNumericCompile.buildWithCap := by
  intro phi
  let x := padded (formulaWord phi)
  let s := side phi
  let source := QuarticSATEncoding.clauses phi
  let fuel := x.2
  let labels := labelFuel fuel s
  let table := tableFuel fuel s
  let ss := QuarticNumericCompile.steps x
  have width : table.length = TableWidth s := table_room phi
  refine ⟨labels,table,width,label_room phi,?_⟩
  have room : vertexCount s ≤ fuel.length := vertex_budget phi
  have paired : List.Forall₂
      (StepMask (QuarticNumericCompileOutput.base s fuel) (selectedRules source)) (selectedSteps source) ss :=
    agrees phi
  have exactOutput := QuarticNumericCompileOutput.exact_with_generator_cap source fuel labels table width ss room paired
  exact (build_at_side x s (side_exact phi)).trans exactOutput

end RSGPaper.QuarticNumericCompileExact

end


theorem solution :
RSGPaper.QuarticNumericCompileExact.StepAgreement →
  RSGPaper.QuarticJointCompiler.CorrectWithCap RSGPaper.QuarticNumericCompile.buildWithCap := by
  exact RSGPaper.QuarticNumericCompileExact.output_correct_with_generator_cap
