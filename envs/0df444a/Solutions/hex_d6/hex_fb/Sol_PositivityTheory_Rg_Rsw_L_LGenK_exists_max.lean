-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.exists_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:47.156145+00:00
-- url     : https://prove2.me/submissions/fd640eb3-89af-4fdf-a256-15e0477ed295

import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTraceZeroLocalNormMulIntegralUnit
import Definitions.hex_af.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKB
import Definitions.hex_3c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKC
import Theorems.hex_53.hex_d7.Thm_PositivityTheory_Rg_Rsw_L_LGenK_finEmb_sigR
import Theorems.hex_5d.hex_33.Thm_PositivityTheory_Rg_Rsw_L_LGenK_prime_valuation_ne_top
import Theorems.hex_64.hex_b9.Thm_PositivityTheory_Rg_Rsw_L_LGenK_isUnit_of_absBar
import Theorems.hex_57.hex_6f.Thm_PositivityTheory_Rg_Rsw_L_LGenK_emb_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F))
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution (σ : E →ₐ[F] E) (hσ1 : σ ≠ AlgHom.id F E) (h2 : Module.finrank F E = 2) :
    ∃ 𝔭 : Ideal (intLoc F E v), 𝔭.IsMaximal ∧ ∀ x, x ∉ 𝔭 → sR v σ x ∉ 𝔭 → IsUnit x := by
  have τ0 : E →ₐ[F] FvBar F v := IsAlgClosed.lift
  obtain ⟨𝔭, hmax, hle⟩ := Ideal.exists_le_maximal _ (prime_valuation_ne_top v τ0)
  refine ⟨𝔭, hmax, fun x hx hsx => isUnit_of_absBar v x fun τ => ?_⟩
  have hone : ∀ w : intLoc F E v, w ∉ 𝔭 → absBar F v (finEmb F v τ0 w) = 1 := by
    intro w hw
    exact le_antisymm (absBar_le_one v τ0 w) (not_lt.1 fun hlt => hw (hle (show w ∈ p0 v τ0 from hlt)))
  rcases emb_cases v σ hσ1 h2 τ0 τ with rfl | rfl
  · exact hone x hx
  · have h5 := hone _ hsx
    rwa [coe_sR, finEmb_sigR] at h5
end PositivityTheory.Rg.Rsw.L.LGenK
