-- Prove2me | solution 1 for GlobalTheory.InertNbr.dv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:35:43.326761+00:00
-- url     : https://prove2.me/submissions/5bd7a766-9b36-4974-8e97-3fb127b6d976

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
import Definitions.hex_2f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulIdem
import Definitions.hex_ed.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMulIntAway
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasing
import Definitions.hex_a2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryElementaryDivisorsInertPrime
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslates
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_SplitPlace_map_mulVec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {R T : Type} [CommRing R] [CommRing T] {n : ℕ}
namespace GlobalTheory.InertNbr
theorem _root_.solution (ψ : R →+* T) (hψ : Function.Surjective ψ) {Λ : (Fin n → R) → Prop} {O : R → Prop} {O' : T → Prop}
    (hΛ : ∀ y, Λ y ↔ ∀ i, O' (ψ (y i))) (hO : ∀ x, O x ↔ O' (ψ x)) {e : R} {u : Fin n → R}
    {A : Matrix (Fin n) (Fin n) R} (h : GlobalTheory.DivDual.Dv Λ O e u A) :
    GlobalTheory.DivDual.Dv (fun z => ∀ i, O' (z i)) O' (ψ e) (fun i => ψ (u i)) (A.map ψ) := by
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  have s : ∀ z : Fin n → T, ∃ y : Fin n → R, z = ψ ∘ y := fun z => by
    choose y hy using fun i => hψ (z i)
    exact ⟨y, funext fun i => (hy i).symm⟩
  have mv : ∀ (M : Matrix (Fin n) (Fin n) R) x, ψ e • M.map ψ *ᵥ (ψ ∘ x) = ψ ∘ (e • M *ᵥ x) := fun M x =>
    funext fun i => by
      rw [Pi.smul_apply, ← RingHom.map_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  have hu : ∀ z : Fin n → R, (fun i => ψ (u i) * (ψ ∘ z) i) = ψ ∘ fun i => u i * z i := fun z =>
    funext fun i => (map_mul ψ _ _).symm
  have sm : ∀ x : Fin n → R, ψ e • (ψ ∘ x) = ψ ∘ (e • x) := fun x => funext fun i => (map_mul ψ _ _).symm
  refine ⟨B.map ψ, fun z hz => ?_, fun y hy => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := s z
    rw [mv]
    exact (hΛ _).1 (h1 z fun i => (hO _).2 (hz i))
  · obtain ⟨y, rfl⟩ := s y
    obtain ⟨z, hz, e⟩ := h2 y ((hΛ _).2 hy)
    exact ⟨ψ ∘ z, fun i => (hO _).1 (hz i), by rw [mv, sm, e]⟩
  · obtain ⟨y, rfl⟩ := s y
    obtain ⟨z, hz, e⟩ := h3 y ((hΛ _).2 hy)
    exact ⟨ψ ∘ z, fun i => (hO _).1 (hz i), by rw [hu, mv, mv, e]⟩
  · obtain ⟨z, rfl⟩ := s z
    obtain ⟨y, hy, e⟩ := h4 z fun i => (hO _).2 (hz i)
    exact ⟨ψ ∘ y, (hΛ _).1 hy, by rw [hu, mv, mv, e]⟩
end GlobalTheory.InertNbr
