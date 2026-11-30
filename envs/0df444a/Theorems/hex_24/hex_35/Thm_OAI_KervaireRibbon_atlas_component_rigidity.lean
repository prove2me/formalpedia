-- Prove2me | Theorems.hex_24.hex_35.Thm_OAI_KervaireRibbon_atlas_component_rigidity
-- name    : OAI.KervaireRibbon.atlas_component_rigidity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:59:29.278648+00:00
-- url     : https://prove2.me/theorems/2435d49d-28d0-4fa3-83dd-4878e3a5a9d8
-- title:
--   Corner rigidity on a component covered by relator disks
-- statement:
--   Let $A$ be a group, $I$ a nonempty finite set with a cyclic permutation $\rho$, $a:I\to A$ the relator coefficients, and $s:I\to\{1,-1\}$ the exponents with $\sum_is_i=\pm1$. Let $(\sigma,\theta)$ be a planar pair of permutations of a finite set $D$ with $\theta$ an involution, and $t:D\to\mathbb Z$ with $t(\theta d)=-t(d)$. A disk atlas for a permutation $\sigma$ of darts and signs $t$ is an injection $(v,i)\mapsto\mathrm{disk}(v,i)$ of $V\times I$ into the darts with polarities $\varepsilon_v=\pm1$, such that $\sigma$ moves $\mathrm{disk}(v,i)$ to $\mathrm{disk}(v,\rho^{\varepsilon_v}i)$ and $t(\mathrm{disk}(v,i))=\varepsilon_vs_i$. The corner of a dart is $u(\theta d)\,u(\sigma d)^{-1}$ for potentials $u:D\to A$, and the vertex corner $\mathrm{vc}(v,i)$ is $a_i$ if $\varepsilon_v=1$ and $a_{\rho^{-1}i}^{-1}$ otherwise. Let $p$ be a dart whose whole component under $\sigma$ and $\theta$ consists of disk darts. If the corner equals the vertex corner at every disk dart other than $p$, then for every $(v,i)$ with $\mathrm{disk}(v,i)=p$,
--   $$
--   \mathrm{vc}(v,i)=u(\theta p)\,u(\sigma p)^{-1}.
--   $$
--
--   So relator corner rigidity holds componentwise inside a larger diagram, for any component made only of relator disks.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/RelatorRigidity.lean#L386-L437

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces
import Definitions.hex_09.hex_72.Def_OAI_GroupTheory_Kervaire_Traversal
import Definitions.hex_07.hex_1b.Def_OAI_GroupTheory_Kervaire_BoundaryFlow
import Definitions.hex_42.hex_99.Def_OAI_GroupTheory_Kervaire_RelatorRigidity

open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

theorem OAI.KervaireRibbon.atlas_component_rigidity [Nonempty I]
    (ρ : Perm I) (hρ : ∀ i j, ρ.SameCycle i j) (a : I → A)
    (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hsum : (∑ i, s i) = 1 ∨ (∑ i, s i) = -1)
    (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d) (t : D → ℤ)
    (ht : ∀ d, t (θ d) = -t d) (hp : planar σ θ)
    (b : DiskAtlas (V := V) ρ a s σ t) (u : D → A) (p : D)
    (hcovered : ∀ d, components σ θ p d → ∃ vi, b.disk vi = d)
    (hu : ∀ v i, b.disk (v,i) ≠ p → vertexCorner ρ a b.ε (v,i) = corner σ θ u (b.disk (v,i))) :
    ∀ vi, b.disk vi = p → vertexCorner ρ a b.ε vi = corner σ θ u p := by sorry
