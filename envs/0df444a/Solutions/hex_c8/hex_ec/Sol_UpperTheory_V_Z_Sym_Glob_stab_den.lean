-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:29:27.184904+00:00
-- url     : https://prove2.me/submissions/a21ff2b6-9b52-4efb-95df-f7044fa0295d

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_0e.hex_d6.Thm_UpperTheory_V_Z_Sym_Glob_stab_cv_mem
import Theorems.hex_1c.hex_e9.Thm_UpperTheory_V_Z_Sym_Glob_stab_smul_int
import Theorems.hex_c2.hex_36.Thm_UpperTheory_V_Z_Sym_Glob_stab_den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {J : Type} [Finite J] (x : J → ∀ v : Pl F, Lsq (Kv v) (cv v Δ))
    (h : ∀ᶠ v in Filter.cofinite, ∀ j, IsIntegral (Ov v) (x j v)) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ j v, IsIntegral (Ov v) (cv v (N : F) • x j v) := by
  classical
  have := Fintype.ofFinite J
  have hS := Filter.eventually_cofinite.mp h
  choose M hM0 hM using fun p : Pl F × J => stab_den_loc p.1 (x p.2 p.1)
  refine ⟨∏ p ∈ hS.toFinset ×ˢ Finset.univ, M p, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun p _ => hM0 p)
  · intro j v
    by_cases hv : v ∈ hS.toFinset
    · have hp : (v, j) ∈ hS.toFinset ×ˢ Finset.univ := Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hp]
      have e : cv v ((M (v, j) * ∏ q ∈ (hS.toFinset ×ˢ Finset.univ).erase (v, j), M q : 𝓞 F) : F) • x j v =
          cv v ((∏ q ∈ (hS.toFinset ×ˢ Finset.univ).erase (v, j), M q : 𝓞 F) : F) •
            (cv v (M (v, j) : F) • x j v) := by
        rw [smul_smul, ← map_mul]
        congr 2
        exact (map_mul (algebraMap (𝓞 F) F) _ _).trans (mul_comm _ _)
      rw [e]
      exact stab_smul_int (stab_cv_mem v _) (hM (v, j))
    · have hv' : ∀ j, IsIntegral (Ov v) (x j v) := by
        by_contra hc
        exact hv (hS.mem_toFinset.mpr hc)
      exact stab_smul_int (stab_cv_mem v _) (hv' j)
end UpperTheory.V.Z.Sym.Glob
