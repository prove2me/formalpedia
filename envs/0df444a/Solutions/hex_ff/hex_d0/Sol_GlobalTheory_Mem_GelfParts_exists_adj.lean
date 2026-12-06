-- Prove2me | solution 1 for GlobalTheory.Mem.GelfParts.exists_adj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:07.830883+00:00
-- url     : https://prove2.me/submissions/85b33b41-713a-4caf-96b2-52fc08a5c7a1

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_76.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotientStatement
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecaying
import Theorems.hex_c1.hex_c0.Thm_GlobalTheory_Mem_GelfParts_gelfA_mem
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_Mem_GelfParts_map_gelfA
import Theorems.hex_9f.hex_bd.Thm_GlobalTheory_Mem_GelfParts_unop_gelfA_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GelfParts
open GlobalTheory.SmoothForms MulOpposite
variable {M : Type} [AddCommGroup M] [Module ℂ M] (P Q : Submodule ℂ M) (B : M → M → ℂ)
  (h1 : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ Q, B (x + x') y = B x y + B x' y)
  (h2 : ∀ x ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, B x (y + y') = B x y + B x y')
include h1 h2
theorem solution {n : ℕ} {E : Fin n → Fin n → Module.End ℂ M} (hE : Formalism.REAL.GlRel E)
    (hP : ∀ a b, ∀ x ∈ P, E a b x ∈ P) (hQ : ∀ a b, ∀ y ∈ Q, E a b y ∈ Q)
    (h : ∀ a b, ∀ x ∈ P, ∀ y ∈ Q, B (E a b x) y = B x (-E a b y)) (k : ℕ) :
    ∃ z ∈ Algebra.adjoin ℂ (Set.range (gelfA E)), (∀ y ∈ Q, z y ∈ Q) ∧
      ∀ x ∈ P, ∀ y ∈ Q, B (gelfA E k x) y = B x (z y) := by
  have hgen : ∀ a b, ((E a b, op (-E a b)) : Module.End ℂ M × (Module.End ℂ M)ᵐᵒᵖ) ∈ adjPairs P Q B h1 h2 :=
    fun a b => ⟨hP a b, fun y hy => by simpa using neg_mem (hQ a b y hy), fun x hx y hy => by simpa using h a b x hx y hy⟩
  have hmem := gelfA_mem (adjPairs P Q B h1 h2) hgen k
  have e1 := map_gelfA (RingHom.fst (Module.End ℂ M) (Module.End ℂ M)ᵐᵒᵖ)
    (fun a b => ((E a b, op (-E a b)) : Module.End ℂ M × (Module.End ℂ M)ᵐᵒᵖ)) k
  have e2 := map_gelfA (RingHom.snd (Module.End ℂ M) (Module.End ℂ M)ᵐᵒᵖ)
    (fun a b => ((E a b, op (-E a b)) : Module.End ℂ M × (Module.End ℂ M)ᵐᵒᵖ)) k
  simp only [RingHom.coe_fst, RingHom.coe_snd] at e1 e2
  obtain ⟨-, m2, m3⟩ := hmem
  refine ⟨(gelfA (fun a b => op (-E a b)) k).unop, unop_gelfA_mem hE k, fun y hy => ?_, fun x hx y hy => ?_⟩
  · have := m2 y hy
    rwa [e2] at this
  · have := m3 x hx y hy
    rwa [e1, e2] at this
