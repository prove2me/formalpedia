-- Prove2me | solution 2 for GlobalTheory.TwBridge.Model.exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:45.020339+00:00
-- url     : https://prove2.me/submissions/cba26c88-e560-419d-b8f6-8aab206ecdf7

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_78.hex_96.Thm_GlobalTheory_SymTieExists_exists_residue
import Theorems.hex_b9.hex_86.Thm_GlobalTheory_SymTieExists_exists_tame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Model
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymBridge GlobalTheory.SymTieExists
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [Field K]
namespace GlobalTheory.TwBridge.Model
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ) (hc : IsCompl P q ι ϖ)
    (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* ℂˣ) :
    ∃ δ : kˣ →* ℂˣ, IsTame δ ∧ ∀ a (u : kˣ), IntAt P a → ∀ hu : IsUnit (redP P a), (u : k) = ι a → δ u = χ hu.unit := by
  obtain ⟨r, hr, h0, hred⟩ := exists_residue P ι hc.int hc.dense
  obtain ⟨μ, hμ, hμv⟩ := exists_tame r (fun x => (h0 x).2) χ
  refine ⟨μ, hμ, fun a u ha hu e => ?_⟩
  let x : 𝒪[k] := ⟨ι a, (hc.int a).2 ha⟩
  have hx : IsUnit x := by
    by_contra h
    have h1 := (h0 x).2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 h)
    rw [hred] at h1
    haveI := P.isPrime
    exact hu.ne_zero h1
  have e1 : Units.map (𝒪[k]).subtype.toMonoidHom hx.unit = u := Units.ext e.symm
  have e2 : Units.map r.toMonoidHom hx.unit = hu.unit := Units.ext (hred a _)
  rw [← e1, hμv, e2]
end GlobalTheory.TwBridge.Model
