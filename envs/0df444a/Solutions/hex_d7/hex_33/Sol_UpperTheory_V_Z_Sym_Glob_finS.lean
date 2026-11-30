-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.finS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:35:45.820765+00:00
-- url     : https://prove2.me/submissions/fcb6c775-8ab8-4110-982d-a7132a781694

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
import Definitions.hex_28.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSTest
import Definitions.hex_57.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
import Definitions.hex_a0.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ExIota
import Theorems.hex_96.hex_1d.Thm_UpperTheory_V_Z_Sym_Glob_clsD
import Theorems.hex_81.hex_a1.Thm_UpperTheory_V_Z_Sym_Glob_finS_cls_of
import Theorems.hex_f2.hex_65.Thm_UpperTheory_V_Z_Sym_Glob_finS_stab
import Theorems.hex_f3.hex_28.Thm_UpperTheory_V_Z_Sym_Glob_finS_test
import Theorems.hex_d2.hex_4c.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_Ov
import Theorems.hex_f1.hex_d2.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_of_coords
import Theorems.hex_20.hex_d1.Thm_UpperTheory_V_Z_Sym_Glob_mem_KD
import Theorems.hex_a5.hex_b4.Thm_UpperTheory_V_Z_Sym_Glob_normOneLevel_le_maximalCompact
import Theorems.hex_70.hex_8b.Thm_UpperTheory_V_Z_Sym_Glob_relIndex_normOneLevel_maximalCompact_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
private theorem eventually_isIntegral_cv {F : Type} [Field F] [NumberField F] (t : F) :
    ∀ᶠ v : Pl F in Filter.cofinite, IsIntegral (Ov v) (cv v t) := by
  have h := (FiniteAdeleRing.algebraMap (𝓞 F) F t).2
  filter_upwards [h] with v hv
  exact isIntegral_Ov.2 hv
private theorem ae_int {F : Type} [Field F] [NumberField F] {Δ : F} (a : Lsq F Δ) :
    ∀ᶠ v : Pl F in Filter.cofinite, IsIntegral (Ov v) (lmap (cv v) Δ a) := by
  filter_upwards [eventually_isIntegral_cv Δ, eventually_isIntegral_cv a.re, eventually_isIntegral_cv a.im] with v h1 h2 h3
  have key := isIntegral_of_coords (O := Ov v) (a := lmap (cv v) Δ a) (m := 1) isIntegral_one
    (by simpa using h1) h2 h3
  simpa using key
private theorem ex_iota {F : Type} [Field F] [NumberField F] (Δ : F) : ∃ ι : DX Δ →* DA Δ, IsIotaD ι := by
  have hall : ∀ g : DX Δ, ∀ᶠ v : Pl F in Filter.cofinite,
      ∀ i j : Fin 2, IsIntegral (Ov v) (Glob.mt (dmap (cv v) Δ g) i j) := by
    intro g
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ae_int (Glob.mt g i j)
  refine ⟨{ toFun := fun γ => ⟨fun v => dmap (cv v) Δ γ, ?_⟩,
            map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · show ∀ᶠ v in Filter.cofinite, dmap (cv v) Δ γ ∈ KD (cv v Δ) (Ov v)
    filter_upwards [hall γ, hall γ⁻¹] with v h1 h2
    rw [mem_KD]
    refine ⟨h1, fun i j => ?_⟩
    have h := h2 i j
    rwa [map_inv] at h
  · exact Subtype.ext (funext fun v => map_one _)
  · exact fun a b => Subtype.ext (funext fun v => map_mul _ a b)
  · intro γ v
    rfl
end

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.FinS := by
  intro F _ _ Δ D h V _ _ ch x B hB
  have := h.real
  obtain ⟨ι, hι⟩ := ex_iota Δ
  exact ⟨⟨finS_cls_of D ι hι (clsD h.neg ι hι) (relIndex_normOneLevel_maximalCompact_ne_zero D h) hB, finS_stab D h (normOneLevel_le_maximalCompact D h) hB⟩,
    finS_test F Δ D h V ch x B hB⟩
end UpperTheory.V.Z.Sym.Glob
