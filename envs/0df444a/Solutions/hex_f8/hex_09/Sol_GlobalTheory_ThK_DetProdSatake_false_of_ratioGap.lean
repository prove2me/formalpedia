-- Prove2me | solution 1 for GlobalTheory.ThK.DetProdSatake.false_of_ratioGap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:41:48.719664+00:00
-- url     : https://prove2.me/submissions/36501f65-7e9d-499f-8bb7-2d1418c330da

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
import Theorems.hex_19.hex_b5.Thm_GlobalTheory_ThK_DetProdSatake_exists_norm_eq_rpow
import Theorems.hex_ae.hex_29.Thm_GlobalTheory_ThK_DetProdSatake_exists_unitary
import Theorems.hex_75.hex_bf.Thm_P2M_GlobalTheory_ThK_DetProdSatake_isSubquotient_prod__4b2295092017
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_35.hex_e0.Thm_GlobalTheory_T_unramified_principal_series_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProdSatake
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open NumberField IsDedekindDomain GlobalTheory.ThK.DetProd GlobalTheory.SmGL GlobalTheory.SplitWeil
namespace GlobalTheory.ThK.DetProdSatake
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (τ : GlobalTheory.CuspRep.CuspSub E 2)
    (w : HeightOneSpectrum (𝓞 E)) (ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin 2) (w.adicCompletion E)))
    (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.Published.JacquetShalikaBound → (GlobalTheory.CuspRep.CG.mk τ).IsUnitary →
    τ.IsLocComp w ρ → IsUnramAt w χ₁ → IsUnramAt w χ₂ → IsDetProdConstAt w 1 1 χ₁ χ₂ ρ.ρ → RatioGapAt w χ₁ χ₂ → False := by
  intro E _ _ _ τ w ρ χ₁ χ₂ hJ _ ⟨f, hf0, hf⟩ h₁ h₂ hP ⟨c, hc, hr⟩
  obtain ⟨s, hs⟩ := exists_norm_eq_rpow h₂
  have hs' : ∀ u, ‖(χ₁ u : ℂ)‖ = nabs _ u ^ (c + s) := fun u => by
    have := hr u
    rw [norm_div, hs, div_eq_iff (Real.rpow_pos_of_pos (nabs_pos' _ u) s).ne'] at this
    rw [this, Real.rpow_add (nabs_pos' _ u)]
  have hQ := isSubquotient_prod₂ (x := 1) (x' := 1) hP
  obtain ⟨ψ₁, u₁, n₁, rfl⟩ := exists_unitary h₁ hs'
  obtain ⟨ψ₂, u₂, n₂, rfl⟩ := exists_unitary h₂ hs
  refine GlobalTheory.T.unramified_principal_series_irreducible E τ w ψ₁ ψ₂ (c + s) s hJ u₁ u₂ n₁ n₂ (by rwa [add_sub_cancel_right]) _ ρ.ρ hQ
    ⟨f, fun g => LinearMap.ext fun v => hf g v⟩ fun e => hf0 ?_
  exact congrArg Representation.IntertwiningMap.toLinearMap e
end GlobalTheory.ThK.DetProdSatake
