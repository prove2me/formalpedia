-- Prove2me | solution 1 for SeveralComplexVariables.holomorphicMap_tendsto_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:14.286258+00:00
-- url     : https://prove2.me/submissions/6604d959-aca5-4437-9529-56ed5989b295

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {U : TopologicalSpace.Opens (ι → ℂ)}
    {κ : Type*} {l : Filter κ} {f : κ → HolomorphicMap U F} {g : HolomorphicMap U F} :
    Tendsto f l (𝓝 g) ↔ TendstoLocallyUniformlyOn
      (fun n => openExtension U (f n).val) (openExtension U g.val) l U := by
  rw [tendsto_subtype_rng, tendsto_iff_openExtension]
end SeveralComplexVariables
