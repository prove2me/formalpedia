-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Size.supp_fin
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:28:44.92875+00:00
-- url     : https://prove2.me/submissions/4d7e050a-7fc9-4b5e-90ba-2b2be33b149d

import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem aux_supp (hS : SzFin) (A : Matrix (Fin n) (Fin n) (Ad E)) :
    (Function.support fun w => Real.posLog (sz (A.map (cW w)))).Finite := by
  refine (hS E (Fin n) (Fin n) A).subset fun w hw => ?_
  by_contra h
  apply hw
  have h1 : sz (A.map (cW w)) ≤ 1 := not_lt.mp h
  have h0 : 0 ≤ sz (A.map (cW w)) := Real.iSup_nonneg fun _ => norm_nonneg _
  show Real.posLog (sz (A.map (cW w))) = 0
  rw [Real.posLog_eq_zero_iff, abs_of_nonneg h0]
  exact h1

theorem aux_le_sz (f : Fin n × Fin n → ℝ) (p : Fin n × Fin n) : f p ≤ ⨆ q, f q :=
  le_ciSup (Set.finite_range f).bddAbove p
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
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem _root_.solution (hS : SzFin) (A : Matrix (Fin n) (Fin n) (Ad E)) :
    (Function.support fun w => Real.posLog (sz (A.map (cW w)))).Finite  := by
  exact aux_supp hS A

