-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.span_eq_Yjt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:14.57758+00:00
-- url     : https://prove2.me/submissions/0ae1baab-1762-40dd-bc44-027839579852

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_23.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_span_iInter
import Theorems.hex_ad.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_clear_den
import Theorems.hex_48.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiR_map
import Theorems.hex_6a.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiK_mem
import Theorems.hex_84.hex_21.Thm_Formalism_MainNotions_ColumnSystems_Pf_map_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_b1.Thm_Formalism_MainNotions_G_PolBridge_map_mem_Pol_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [CharZero (KK O)] (LL : ChainLetters N) (hli : LinearIndependent O (psiR (r := r) O LL))
    (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg)
    {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    (hC1 : ∀ (k : Fin q) (G : MvPolynomial (Fin N × Fin r) O), G ∈ Pol O r LL.deg →
      (MvPolynomial.map (algebraMap O (KK O)) G ∈ YCond (KK O) (r := r) LL (J k) (M k) ↔
        G ∈ Submodule.span O (psiR O LL '' sK LL J M k))) :
    Submodule.span (KK O) (psiR (KK O) LL '' sAll LL J M) = Yjt (KK O) (r := r) LL J M := by
  have hinj : Function.Injective (algebraMap O (KK O)) := IsFractionRing.injective O (KK O)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show psiR (KK O) LL x ∈ Yjt (KK O) (r := r) LL J M
    rw [Yjt, Submodule.mem_inf, Submodule.mem_iInf]
    refine ⟨(psiK_mem LL hrange x).2, fun k => ?_⟩
    rw [← psiR_map]
    exact (hC1 k _ (psiK_mem LL hrange x).1).2 (Submodule.subset_span ⟨x, hx k, rfl⟩)
  · intro F hF
    obtain ⟨d, G, hd, hG⟩ := clear_den F
    have hdF : d • F ∈ Yjt (KK O) (r := r) LL J M := by
      rw [← algebraMap_smul (KK O) d F]; exact Submodule.smul_mem _ _ hF
    rw [← hG, Yjt, Submodule.mem_inf, Submodule.mem_iInf] at hdF
    have hGP : G ∈ Pol O r LL.deg := (map_mem_Pol_iff _ hinj _ G).1 hdF.1
    have hGs : G ∈ Submodule.span O (psiR O LL '' sAll LL J M) :=
      mem_span_iInter hli (sK LL J M) (hrange ▸ hGP) (fun k => (hC1 k G hGP).1 (hdF.2 k))
    have h1 := map_span LL _ G hGs
    rw [hG, ← algebraMap_smul (KK O) d F] at h1
    exact (Submodule.smul_mem_iff _ (fun h0 => hd (hinj (by rw [h0, map_zero])))).1 h1
end Formalism.MainNotions.ColumnSystems.Pf
