-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.dat_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:34:07.853239+00:00
-- url     : https://prove2.me/submissions/d60fa627-84a8-495f-8cba-5507b7a360ff

import Definitions.hex_73.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatIso
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_H90
import Definitions.hex_f8.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatSmul
import Definitions.hex_35.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LcountNorm
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator
import Theorems.hex_b8.hex_3e.Thm_UpperTheory_V_Z_Sym_Loc_datIso
import Theorems.hex_7c.hex_10.Thm_UpperTheory_V_Z_Sym_Loc_h90
import Theorems.hex_27.hex_4d.Thm_UpperTheory_V_Z_Sym_Loc_ofE_mul
import Theorems.hex_11.hex_36.Thm_UpperTheory_V_Z_Sym_Loc_sigL_mul
import Theorems.hex_e3.hex_5e.Thm_UpperTheory_V_Z_Sym_Loc_sigL_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (L : IsLoc O Δ) {c : K} {d m : EL Δ τ} (h : IsDat c d m) {d₀ : EL Δ τ} (h₀ : d₀ * sigL d₀ = ofE Δ (ω : Etau K τ)) :
    ∃ m', IsDat c d₀ m' ∧ ∀ t : K, lcount O c d (t • m) = lcount O c d₀ (t • m') := by
  have h1 : (ω : Etau K τ) * (algebraMap K (Etau K τ) τ - ω) = 1 := by
    ext <;> simp
  have hω : IsUnit (ofE Δ (ω : Etau K τ)) := by
    refine isUnit_iff_exists_inv.2 ⟨ofE Δ (algebraMap K (Etau K τ) τ - ω), ?_⟩
    rw [← ofE_mul, h1]
    ext <;> simp [ofE]
  have hd : IsUnit d := isUnit_of_mul_isUnit_left (h.d_norm ▸ hω)
  obtain ⟨u, hu⟩ := hd
  have hβ : ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * d₀ * sigL (((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * d₀) = 1 := by
    have hn := h.d_norm
    rw [← hu] at hn
    calc ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * d₀ * sigL (((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * d₀)
        = ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * sigL ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * (d₀ * sigL d₀) := by
          rw [sigL_mul]; ring
      _ = ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * sigL ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * ((u : EL Δ τ) * sigL (u : EL Δ τ)) := by
          rw [h₀, hn]
      _ = (((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * (u : EL Δ τ)) * sigL (((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * (u : EL Δ τ)) := by
          rw [sigL_mul]; ring
      _ = 1 := by simp [sigL_one]
  obtain ⟨y, hy⟩ := h90 O K Δ τ L h.reg _ hβ
  have key : d * sigL (y : EL Δ τ) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) = d₀ := by
    rw [hy, ← hu]
    calc (u : EL Δ τ) * (((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * d₀ * (y : EL Δ τ)) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ)
        = ((u : EL Δ τ) * ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ)) * d₀ * ((y : EL Δ τ) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ)) := by
          ring
      _ = d₀ := by simp
  refine ⟨m * y * star (sigL (y : EL Δ τ)), ?_, fun t => ?_⟩
  · have hD := (datIso O K Δ τ c d m y).2 h
    rwa [key] at hD
  · have e := (datIso O K Δ τ c d (t • m) y).1
    rw [key, smul_mul_assoc, smul_mul_assoc] at e
    exact e
end UpperTheory.V.Z.Sym.Loc
