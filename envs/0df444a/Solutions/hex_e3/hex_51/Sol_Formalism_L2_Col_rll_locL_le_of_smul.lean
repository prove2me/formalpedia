-- Prove2me | solution 1 for Formalism.L2.Col.rll_locL_le_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:33.451788+00:00
-- url     : https://prove2.me/submissions/c8449755-cdcd-4e62-a8d1-6d276e7d9bec

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_de.hex_af.Thm_Formalism_L2_DIV_fr_inv_int
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d1.hex_e4.Thm_Formalism_UG_P_levelaf_algebraMap_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {L L' : Submodule (𝓞 E) (Fin n → E)} {d : 𝓞 F}
    (hd : d ∉ v.asIdeal) (h : ∀ l ∈ L', algebraMap (𝓞 F) (𝓞 E) d • l ∈ L) :
    Formalism.L2.Herm.locL v L' ≤ Formalism.L2.Herm.locL v L := by
  unfold Formalism.L2.Herm.locL latS
  rw [Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  let c : Formalism.BasicNotions.intV E v := ⟨(1 : E) ⊗ₜ[F] (algebraMap (𝓞 F) (v.adicCompletion F) d)⁻¹,
    Subring.subset_closure (Or.inr ⟨⟨_, Formalism.L2.DIV.fr_inv_int v d hd⟩, rfl⟩)⟩
  have hne : algebraMap (𝓞 F) (v.adicCompletion F) d ≠ 0 :=
    levelaf_algebraMap_ne_zero v d (fun h0 => hd (h0 ▸ zero_mem _))
  have e : (fun i => inclE (F := F) (v.adicCompletion F) (l i)) =
      c • (fun i => inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) d • l) i)) := by
    funext i
    show (l i) ⊗ₜ[F] (1 : v.adicCompletion F) =
      ((1 : E) ⊗ₜ[F] (algebraMap (𝓞 F) (v.adicCompletion F) d)⁻¹) * (((algebraMap (𝓞 F) (𝓞 E) d • l) i) ⊗ₜ[F] 1)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have e1 : (algebraMap (𝓞 F) (𝓞 E) d • l) i = (algebraMap (𝓞 F) F d) • l i := by
      rw [Pi.smul_apply, Algebra.smul_def, Algebra.smul_def]
      congr 1
    rw [e1, TensorProduct.smul_tmul, Algebra.smul_def]
    have e2 : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d) = algebraMap (𝓞 F) (v.adicCompletion F) d :=
      (IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) d).symm
    rw [e2, mul_inv_cancel₀ hne]
  rw [SetLike.mem_coe]
  show (fun i => inclE (F := F) (v.adicCompletion F) (l i)) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h l hl, rfl⟩)
end Formalism.L2.Col
