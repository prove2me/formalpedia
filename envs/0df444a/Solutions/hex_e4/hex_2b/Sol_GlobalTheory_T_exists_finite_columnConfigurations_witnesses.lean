-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_columnConfigurations_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:20:05.432847+00:00
-- url     : https://prove2.me/submissions/81aaf05d-815b-49a8-9da9-8381d4b06db9

import Mathlib
import Definitions.hex_3f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteColumnConfigurationsWitnesses
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
import Definitions.hex_05.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteColumnConfigurationsWitnessesStatement
import Theorems.hex_07.hex_c3.Thm_GlobalTheory_Mem_HFld_chiC_eq
import Theorems.hex_52.hex_a2.Thm_GlobalTheory_Mem_HFld_finite_piG
import Theorems.hex_b7.hex_b1.Thm_GlobalTheory_Mem_HFld_finite_qFns
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_Mem_HFld_norm_piG_le
import Theorems.hex_6c.hex_f6.Thm_GlobalTheory_Mem_HFld_qC_of_not_mem
import Theorems.hex_35.hex_7f.Thm_GlobalTheory_Mem_HFld_qC_subset
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
namespace GlobalTheory.Mem.HFld
open Formalism.L2.DIV
theorem exists_finite_cfg : ∀ (P : Pre) (f : Top.Fr P) (F F₀ : IntermediateField ℚ ℂ) (Ξ : Set (Formalism.L2.Host.HChar P.host.E)),
  ∃ (n : ℕ) (Wt : Fin n → Σ B0 : Base, Σ px0 : PreX B0.toPre, Col2.ColIn B0 px0),
    (∀ i, (Wt i).1.fields.Ok ∧ (Wt i).2.2.Ok) ∧
    ∀ (B : Base) (px : PreX B.toPre) (I : Col2.ColIn B px), B.fields.Ok → I.Ok → B.toPre = P → HEq I.C f → B.KsC = F →
      B.fixedCoefficientFieldInComplex = F₀ → HEq (Set.range I.xi) Ξ → ∃ i, GlobalTheory.Mem.HFld.SameCfg B px I (Wt i).1 (Wt i).2.1 (Wt i).2.2 := by
  intro P f F F₀ Ξ
  classical
  let admitted : (Σ B0 : Base, Σ px0 : PreX B0.toPre, Col2.ColIn B0 px0) → Prop := fun x =>
    x.1.fields.Ok ∧ x.2.2.Ok ∧ x.1.toPre = P ∧ HEq x.2.2.C f ∧ x.1.KsC = F ∧ x.1.fixedCoefficientFieldInComplex = F₀ ∧ HEq (Set.range x.2.2.xi) Ξ
  let Tr : Type := (Fin 2 → 𝓞 P.host.E) × (Fin P.R.m → HeightOneSpectrum (𝓞 P.host.E) → 𝓞 P.host.E → ℂ) ×
    (Formalism.L2.Host.HChar P.host.E → Finset (HeightOneSpectrum (𝓞 P.host.E)))
  let T : Set Tr := {t | ∃ x, admitted x ∧ HEq x.2.1.piG t.1 ∧ HEq (chiC x.2.2) t.2.1 ∧ HEq (qC x.2.2) t.2.2}
  have hT : T.Finite := by
    by_cases hΞ : Ξ.Finite
    · refine ((finite_piG P).prod ((Set.finite_singleton (chiOf f)).prod (finite_qFns hΞ))).subset ?_
      rintro ⟨t1, t2, t3⟩ ⟨⟨B, px, I⟩, ⟨-, hI, hP, hC, -, -, hX⟩, h1, h2, h3⟩
      dsimp only at hI hP hC hX h1 h2 h3
      subst hP
      cases eq_of_heq hC
      cases eq_of_heq hX
      cases eq_of_heq h1
      cases eq_of_heq h2
      cases eq_of_heq h3
      refine ⟨fun i φ => norm_piG_le px i φ, chiC_eq I hI, fun ξ => qC_subset I hI ξ, fun ξ hξ => qC_of_not_mem I hξ⟩
    · convert Set.finite_empty
      ext ⟨t1, t2, t3⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨B, px, I⟩, ⟨-, -, hP, -, -, -, hX⟩, -⟩
      dsimp only at hP hX
      subst hP
      exact hΞ (eq_of_heq hX ▸ Set.finite_range I.xi)
  have hch : ∀ t : T, ∃ x, admitted x ∧ HEq x.2.1.piG t.1.1 ∧ HEq (chiC x.2.2) t.1.2.1 ∧ HEq (qC x.2.2) t.1.2.2 := fun t => t.2
  choose w hwA hwR using hch
  haveI := hT.fintype
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T, fun i => w (e.symm i), fun i => ⟨(hwA _).1, (hwA _).2.1⟩, ?_⟩
  intro B px I hBo hIo hP hC hK hL hX
  have hx : admitted ⟨B, px, I⟩ := ⟨hBo, hIo, hP, hC, hK, hL, hX⟩
  subst hP
  have ht : ((px.piG, chiC I, qC I) : Tr) ∈ T := ⟨⟨B, px, I⟩, hx, HEq.rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨e ⟨_, ht⟩, ?_⟩
  have key : ∀ s : T, s = ⟨_, ht⟩ → GlobalTheory.Mem.HFld.SameCfg B px I (w s).1 (w s).2.1 (w s).2.2 := by
    rintro s rfl
    obtain ⟨-, -, h3, h4, -, -, h6⟩ := hwA ⟨_, ht⟩
    obtain ⟨r1, r2, r3⟩ := hwR ⟨_, ht⟩
    exact ⟨h3.symm, hC.trans h4.symm, hX.trans h6.symm, r1.symm, r2.symm, r3.symm⟩
  exact key _ (e.symm_apply_apply _)
end GlobalTheory.Mem.HFld
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : ∀ (P : Pre) (f : Top.Fr P) (F F₀ : IntermediateField ℚ ℂ) (Ξ : Set (Formalism.L2.Host.HChar P.host.E)),
  ∃ (n : ℕ) (Wt : Fin n → Σ B0 : Base, Σ px0 : PreX B0.toPre, Col2.ColIn B0 px0),
    (∀ i, (Wt i).1.fields.Ok ∧ (Wt i).2.2.Ok) ∧
    ∀ (B : Base) (px : PreX B.toPre) (I : Col2.ColIn B px), B.fields.Ok → I.Ok → B.toPre = P → HEq I.C f → B.KsC = F →
      B.fixedCoefficientFieldInComplex = F₀ → HEq (Set.range I.xi) Ξ → ∃ i, GlobalTheory.Mem.HFld.SameCfg B px I (Wt i).1 (Wt i).2.1 (Wt i).2.2 := by
  first | exact @GlobalTheory.Mem.HFld.exists_finite_cfg | exact GlobalTheory.Mem.HFld.exists_finite_cfg | (intros; apply GlobalTheory.Mem.HFld.exists_finite_cfg <;> assumption)
