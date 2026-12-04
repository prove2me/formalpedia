-- Prove2me | Theorems.hex_26.hex_f3.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_terminal_enumeration
-- name    : OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:39:45.399086+00:00
-- url     : https://prove2.me/theorems/26f362f7-8889-5eed-baf6-3e0a9fa7f128
-- title:
--   OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration` of [lean/OAI/Computability/MultitapeWeakETH/TerminalEnumeration.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/TerminalEnumeration.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.MultitapeWeakETH.NativeGrid`, with `open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords`, `open PairSimulation LocalHistory TraversalRoles TraversalRows Filter DescriptorSpace ScheduledTrace`, `open FactorizedCompression`, `open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)`, `open scoped Classical Fin.CommRing`):
--
--   ```lean
--   theorem terminal_enumeration (f : B.Entry → R) (hf : B.IsSolution f) :
--       ∃ eval : SharedQuery → Option SharedData, Poly eval ∧
--       let b := 4*stepSize B
--       ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length=N →
--         let s := index b volume.length
--         let budget := (searchWidth (2*b) volume).length
--         let u := stepSize B*s
--         let n := scale B s
--         let w := CursorBounds.wordBits 1 n
--         let X := source B s
--         let E := B.execute f hf s (lanes_fit B s) X
--         let _ : Fintype E.Choices := choiceFintype E
--         let pub : Fin 11 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := fun _ => 0
--         let layout := BlockProgram.layout B 0 X.positions s
--         let m := entryMemory B (3*u) u n s w
--         let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
--         let resident := CompiledResident.resident B f hf 0 X.positions s n initial
--           (Frame.data (k:=8) (BlockHeaderRun.header w layout 0+6) m)
--         let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)
--         ∃ H : Result resident pub (levelWords layout) (directoryRows layout) n (BlockClock.small B 1 n)
--           (s*(S.steps+1)*(rate*X.positions)+4) E (executeOrigins B f hf s (lanes_fit B s) X) _
--           (nativeReaders (B:=B) (f:=f) (hf:=hf) (lanes_fit B s) X) [] (some 0) m,
--           ∀ weight : SharedData → V,
--             ReaderEnumeration.treeSum (fun outer => ReaderEnumeration.treeSum
--               (fun inner => (eval ((volume,outer),inner)).elim 0 weight) budget []) budget [] =
--             ∑ z, let Y := E.finalState z
--                  let log := writes (CallProgram.storeEvents [] (eventLog (H.trace.cut.part z).logs))
--                  ∑ h : (e : Y.network.Edge) → Y.network.Payload e,
--                    weight ((log,widths Y,inverse Y), List.ofFn ((TerminalGatherGeometry.payload Y).symm h))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Adic.power_inst`, `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Poly`, `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecOption`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd` and `OAI.Computability.IntegerMultiplication.Code.instCodecUnit` (definitions bundle `OAIQ684E000` of this split); `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.refreshMultiplier`, `OAI.Computability.VPVNP.Compression.shrinkComparison`, `OAI.Computability.VPVNP.Compression.shrinkMultiplier`, `OAI.Computability.VPVNP.LiveStageLink.codeSize`, `OAI.Computability.VPVNP.MotifConversion.parameterData`, `OAI.Computability.VPVNP.MotifGrid.realWidths`, `OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates`, `OAI.Computability.VPVNP.Compression.BlockSchedule.baseDegree`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portComparison`, `OAI.Computability.VPVNP.Compression.BlockSchedule.portSupply`, `OAI.Computability.VPVNP.Compression.DegreeRefresh.Tie`, `OAI.Computability.VPVNP.Compression.Refresh.expanderMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieMass`, `OAI.Computability.VPVNP.Compression.Refresh.tieSource`, `OAI.Computability.VPVNP.Compression.Refresh.tieTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandMass`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandSource`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.demandTarget`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supply`, `OAI.Computability.VPVNP.Compression.ShrinkMotif.supplyMass`, `OAI.Computability.VPVNP.Compression.State.network`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Visit`, `OAI.Computability.VPVNP.MotifBlocks.FixedBlock`, `OAI.Computability.VPVNP.MotifGrid.StrictGrids`, `OAI.Computability.VPVNP.MotifParameters.Data.Entry`, `OAI.Computability.VPVNP.MotifParameters.Data`, `OAI.Computability.VPVNP.NetworkKernel.Network`, `OAI.Computability.VPVNP.WireTensor.Tensor`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.Entry`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.IsSolution` and `OAI.Computability.VPVNP.CompressorRecords.Schedule.Pass` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.MultitapeWeakETH.DyadicBudget.index`, `OAI.Computability.MultitapeWeakETH.ReaderEnumeration.treeSum`, `OAI.Computability.VPVNP.CursorBounds.wordBits`, `OAI.Computability.VPVNP.CompressorRecords.Frame.PCs`, `OAI.Computability.VPVNP.CompressorRecords.Frame.Regs`, `OAI.Computability.VPVNP.PairSimulation.TraversalRows.leafLayer`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.N` and `OAI.Computability.VPVNP.PairSimulation.TraversalRoles.Role` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.VPVNP.BurstRAM.eventLog`, `OAI.Computability.VPVNP.Compression.StateExecution`, `OAI.Computability.VPVNP.CompressorRecords.SelectedLevel`, `OAI.Computability.VPVNP.CompressorRecords.executeOrigins`, `OAI.Computability.VPVNP.Compression.BlockSchedule.laneBits`, `OAI.Computability.VPVNP.Compression.BlockSchedule.positionFactor`, `OAI.Computability.VPVNP.Compression.Procedure.repeatWitnesses`, `OAI.Computability.VPVNP.Compression.State.positions`, `OAI.Computability.VPVNP.Compression.StateExecution.Choices`, `OAI.Computability.VPVNP.Compression.StateExecution.finalState`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun.header`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Layout`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.directoryRows`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelWords`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.siteOrder`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.execute`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.procedure`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.procedureWitnesses`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.catalog` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.size` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.Schedule.Slot` (definitions bundle `OAIQ684E004` of this split); `OAI.Computability.MultitapeWeakETH.DyadicBudget.lanes_fit`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.searchWidth`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.stepSize`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.choiceFintype`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Banks`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Candidate`, `OAI.Computability.MultitapeWeakETH.NativeGrid.CellBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.SharedData`, `OAI.Computability.MultitapeWeakETH.NativeGrid.SharedQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.WriteBytes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.scale`, `OAI.Computability.MultitapeWeakETH.NativeGrid.source` and `OAI.Computability.VPVNP.PairSimulation.TraversalRoles.TaggedLayer` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.arcCount` and `OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.width` (definitions bundle `OAIQ684E007` of this split); `OAI.Computability.MultitapeWeakETH.TerminalWords.inverse` and `OAI.Computability.MultitapeWeakETH.TerminalWords.widths` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.VPVNP.PairSimulation.TerminalGatherGeometry.payload` (definitions bundle `OAIQ684E012` of this split); `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.descriptorRate` (definitions bundle `OAIQ684E020` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.layout`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.script`, `OAI.Computability.VPVNP.CompressorRecords.Frame.data`, `OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.program`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.plan`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Cut`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.slots` and `OAI.Computability.VPVNP.CompressorRecords.Schedule.Online.regs` (definitions bundle `OAIQ684E029` of this split); `OAI.Computability.MultitapeWeakETH.CallProgram.storeEvents`, `OAI.Computability.MultitapeWeakETH.NativeGrid.entryMemory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.writes` and `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.cut` (definitions bundle `OAIQ684E030` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockClock.small`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.resident` and `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.Resident` (definitions bundle `OAIQ684E031` of this split); `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.Result`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.nativePassRate` and `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.nativeReaders` (definitions bundle `OAIQ684E035` of this split).
--
--   **Used by.** The proof of `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_branches` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/TerminalEnumeration.lean (declaration OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration)

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_4c.hex_98.Def_OAIQ684E020

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords
open PairSimulation LocalHistory TraversalRoles TraversalRows Filter DescriptorSpace ScheduledTrace
open FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R V : Type} [Field k] [Field R] [AddCommMonoid V] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory BlockClock.small

set_option maxHeartbeats 1400000 in
theorem terminal_enumeration (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ eval : SharedQuery → Option SharedData, Poly eval ∧
    let b := 4*stepSize B
    ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length=N →
      let s := index b volume.length
      let budget := (searchWidth (2*b) volume).length
      let u := stepSize B*s
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let X := source B s
      let E := B.execute f hf s (lanes_fit B s) X
      let _ : Fintype E.Choices := choiceFintype E
      let pub : Fin 11 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := fun _ => 0
      let layout := BlockProgram.layout B 0 X.positions s
      let m := entryMemory B (3*u) u n s w
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let resident := CompiledResident.resident B f hf 0 X.positions s n initial
        (Frame.data (k:=8) (BlockHeaderRun.header w layout 0+6) m)
      let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)
      ∃ H : Result resident pub (levelWords layout) (directoryRows layout) n (BlockClock.small B 1 n)
        (s*(S.steps+1)*(rate*X.positions)+4) E (executeOrigins B f hf s (lanes_fit B s) X) _
        (nativeReaders (B:=B) (f:=f) (hf:=hf) (lanes_fit B s) X) [] (some 0) m,
        ∀ weight : SharedData → V,
          ReaderEnumeration.treeSum (fun outer => ReaderEnumeration.treeSum
            (fun inner => (eval ((volume,outer),inner)).elim 0 weight) budget []) budget [] =
          ∑ z, let Y := E.finalState z
               let log := writes (CallProgram.storeEvents [] (eventLog (H.trace.cut.part z).logs))
               ∑ h : (e : Y.network.Edge) → Y.network.Payload e,
                 weight ((log,widths Y,inverse Y), List.ofFn ((TerminalGatherGeometry.payload Y).symm h)) := by
  sorry

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end
