-- Prove2me | solution 1 for PositivityTheory.EqVol.hatRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:52:05.215433+00:00
-- url     : https://prove2.me/submissions/86fa0100-adfa-4f7f-8116-6e10d352c7b6

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Theorems.hex_be.hex_92.Thm_PositivityTheory_EqVol_exists_dualBasis
import Theorems.hex_68.hex_20.Thm_PositivityTheory_EqVol_coordR_tmul
import Theorems.hex_97.hex_ba.Thm_PositivityTheory_EqVol_coordR_hat
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_28.hex_b5.Thm_PositivityTheory_EqVol_incl_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace PositivityTheory.EqVol
theorem _root_.solution : HatRat := by
  intro F E _ _ _ _ _ N Λ hΛ x
  constructor
  · intro hx
    obtain ⟨k, y, l, hy, hl, hsum⟩ := exists_dualBasis (F := F) hΛ
    have key : ∀ b : F, algebraMap F (FiniteAdeleRing (𝓞 F) F) b ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F →
        b ∈ (algebraMap (𝓞 F) F).range := by
      intro b hb
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro v
      have hv := (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).1
        (GroundTheory.Global.mem_integralFiniteAdeles.1 hb v)
      rwa [IsDedekindDomain.FiniteAdeleRing.algebraMap_apply,
        IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    have hc : ∀ j, ∃ o : 𝓞 F, l j x = algebraMap (𝓞 F) F o := by
      intro j
      have h1 := coordR_hat (hl j) hx
      have h2 : (fun i => inclAd F E (x i)) = fun i => (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] x i := rfl
      rw [h2, coordR_tmul, Algebra.smul_def, mul_one] at h1
      obtain ⟨o, ho⟩ := key _ h1
      exact ⟨o, ho.symm⟩
    rw [hsum x]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    obtain ⟨o, ho⟩ := hc j
    rw [ho, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_of_tower_mem Λ o (hy j)
  · intro hx
    exact incl_mem_hat hx
end PositivityTheory.EqVol
